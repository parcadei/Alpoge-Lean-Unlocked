import P.FourthPowerBound_M42110
import P.FilteredLiftComparisonConstant_M49628

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition w_arith.E.finite_set_log_bound w_arith.Tow_100

namespace fourth_power_bound_transfer

theorem filtered_model_lift_mono_1 {h y y' c a : ℕ} (ha : rooted_direction_relation h y c a) (hy : y ≤ y') : rooted_direction_relation h y' c a :=
  ha.trans (tower_monotone (h + 2) (Nat.add_le_add_right hy c))

theorem complexity_lower_bound (s q t : ℕ) (hq : 3 ≤ q) : 24 ≤ six_mul_shifted_parameter_product s q t :=
  calc 24 = 6 * 1 * 4 * 1 := rfl
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem marked_order_le_complexity (s q t : ℕ) : marked_ideal_order q t ≤ six_mul_shifted_parameter_product s q t :=
  calc 6 * q * (t + 1) = 6 * (t + 1) * q * 1 := by ring
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem degree_succ_le_two_pow (d q l : ℕ) : ValuationOperatorBounds.pow_four_half_size_sub_one q l + 1 ≤ 2 ^ (d + q + l + 5) := by
  have h4 : 0 < 4 ^ ((l + ValuationOperatorBounds.add_four q + 1) / 2) := by positivity
  have h : 4 ^ ((l + ValuationOperatorBounds.add_four q + 1) / 2) ≤ 2 ^ (d + q + l + 5) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by unfold ValuationOperatorBounds.add_four; omega)
  unfold ValuationOperatorBounds.pow_four_half_size_sub_one
  omega

theorem filtered_lift_degree_bound {y q s l m : ℕ} (hy : 20 ≤ y) (hq : q ≤ y) (hl : l ≤ y) (hm : m + 1 ≤ 2 ^ (y + 5)) :
    rooted_direction_relation 0 y 20 (lifting_degree_bound q s l m) := by
  have n := @nat_bound_of_large_parameter 0 y hy
  have Y : rooted_direction_relation 0 y 0 y := filtered_model_lift_of_le_pow Nat.lt_two_pow_self.le
  have M : rooted_direction_relation 0 y 5 (m + 1) := filtered_model_lift_of_le_pow hm
  show rooted_direction_relation 0 y 20 (4 * q * (m + 1) * (8 * (m + 1) ^ 2 * (l - (2 * s + 1))))
  exact ((((n 4).mul (Y.hei_100 hq)).mul M).mul
    (((n 8).mul (M.pow 2)).mul (Y.hei_100 ((Nat.sub_le l (2 * s + 1)).trans hl)))).mono (by decide)

theorem filtered_lift_combined_bound_1 {y d q r : ℕ} (hy : 20 ≤ y) (hd : d ≤ y) (hq : q ≤ y) (hr : r ≤ y) :
    rooted_direction_relation 0 y 20 (combined_polynomial_bound_1 d q r) := by
  have n := @nat_bound_of_large_parameter 0 y hy
  have Y : rooted_direction_relation 0 y 0 y := filtered_model_lift_of_le_pow Nat.lt_two_pow_self.le
  have D := Y.hei_100 hd
  have Q := Y.hei_100 hq
  have R := Y.hei_100 hr
  show rooted_direction_relation 0 y 20
    (100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + 100 * (d + 1) ^ 3)
  exact (((((n 100).mul ((Q.add (n 1)).pow 3)).mul (((D.add Q).add (n 2)).pow 2)).add
    (((n 100).mul D).mul ((R.add (n 1)).pow 4))).add ((n 100).mul ((D.add (n 1)).pow 3))).mono (by decide)

end fourth_power_bound_transfer

open fourth_power_bound_transfer in
theorem natural_compatibility : fourth_power_bound_transfer := by
  intro d q t hq _ ha K
  have hl : 24 ≤ degree_growth_parameter_bound_1 q t := complexity_lower_bound _ q t hq
  have hr : marked_ideal_order q t ≤ degree_growth_parameter_bound_1 q t := marked_order_le_complexity _ q t
  have hy : 20 ≤ degree_growth_bound_2 d q t := by unfold degree_growth_bound_2; omega
  have hd : d ≤ degree_growth_bound_2 d q t := by unfold degree_growth_bound_2; omega
  have hq' : q ≤ degree_growth_bound_2 d q t := by unfold degree_growth_bound_2; omega
  have hl' : degree_growth_parameter_bound_1 q t ≤ degree_growth_bound_2 d q t := by unfold degree_growth_bound_2; omega
  have hy' : 20 ≤ 4 * degree_growth_bound_2 d q t + 130 := by omega
  have hb : degree_growth_bound_2 d q t ≤ 4 * degree_growth_bound_2 d q t + 130 := by omega
  have ha' : degree_parameter_bound d q t ^ 4 ≤ 2 ^ (4 * degree_growth_bound_2 d q t + 130) :=
    ha.trans (Nat.pow_le_pow_right two_pos (by omega))
  have O := filtered_model_lift_mono_1 (filtered_model_lift_block (le_add_right hy) K.prime_condition_change_point).prime_condition_change_point (by omega :
    degree_growth_bound_2 d q t + (100 + 30) ≤ 4 * degree_growth_bound_2 d q t + 130)
  have J := filtered_model_lift_prime_residue hy' ha' O
  have n := @nat_bound_of_large_parameter 1 _ hy'
  have Q := (J.add (n 1)).mul O
  have A := filtered_model_lift_mono_1 (filtered_lift_degree_bound (s := ValuationOperatorBounds.polynomial_size_bound_add_three q) hy hq' hl'
    (degree_succ_le_two_pow d q (degree_growth_parameter_bound_1 q t))).up hb
  have C := filtered_model_lift_mono_1 (filtered_lift_combined_bound_1 hy hd hq' (hr.trans hl')).up hb
  have D : rooted_direction_relation 1 (4 * degree_growth_bound_2 d q t + 130) 0 d :=
    (filtered_model_lift_of_le_pow Nat.lt_two_pow_self.le).hei_100 (hd.trans hb)
  have X := ((n 3).mul A).add ((n 8).mul D)
  exact ((((((X.add ((n 2).mul Q)).add (n 1)).mul C).add J).add Q).add (n 1)).mono (by decide)

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
