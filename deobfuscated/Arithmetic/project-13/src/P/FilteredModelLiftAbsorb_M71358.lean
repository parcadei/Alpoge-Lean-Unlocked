import P.ConstantH_M44363
import P.Tower_M26075
import P.AffineChartOfStalkCondition_M73618
import P.LiftMonoBounds_M40786
import P.MemSupMultiplesIff_M70776
import P.IntegralPolynomialTests_M18430
import P.FilteredLiftPow_M58054

namespace w_arith.triple_place_condition
open E translated_modular_norm E.finite_set_log_bound MultivariatePolynomialCoefficients
open Tow_100 (filtered_lift_pow)

theorem filtered_model_lift_absorb {y c y' a : ℕ} (h : rooted_direction_relation 0 y c a) (le : y + c ≤ y') : rooted_direction_relation 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem filtered_model_lift_of_le_pow_1 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : rooted_direction_relation 0 y 0 a :=
  filtered_model_lift_of_le_pow (h.trans (Nat.pow_le_pow_right two_pos le))

theorem filtered_lift_comparison_constant {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : rooted_direction_relation 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : rooted_direction_relation 0 y 0 K) :
        rooted_direction_relation 0 (y + 3 * i + 100) 0 (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a K) := by
  have n := @nat_bound_of_large_parameter 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : rooted_direction_relation 0 y 0 (a ^ 2) := filtered_model_lift_of_le_pow_1 ha hi
  have A : rooted_direction_relation 0 y 0 a := b.hei_100 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul
      ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono
      (c' := 30) (by decide)
  have H := filtered_lift_pow
    (((filtered_lift_pow (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (filtered_lift_pow E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono
          (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, rooted_direction_relation 0 y c z → c ≤ 30 → rooted_direction_relation 0 (y + 2 * i + 30) 0 z :=
      fun h hc => filtered_model_lift_absorb h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (filtered_model_lift_absorb H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20)
        (by decide)
  have Z := filtered_lift_pow Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact filtered_model_lift_absorb ((((filtered_model_lift_absorb X (show _ ≤ y + 3 * i + 60 by omega)).mul
      (filtered_model_lift_absorb Z (by omega))).add
    (filtered_model_lift_absorb (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

end w_arith.triple_place_condition
