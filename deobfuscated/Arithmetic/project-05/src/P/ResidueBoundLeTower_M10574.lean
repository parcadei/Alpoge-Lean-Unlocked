import P.FourthPowerBound_M42110

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition w_arith.E.finite_set_log_bound w_arith.Tow_100

theorem residue_bound_le_tower (hD : twice_parameter_bound_le_pow) (hK : model_height_condition) (hS : filtered_model_lift_transfer) (hB : basic_arithmetic_hypothesis)
    (hA : fourth_power_bound_1) (hT : fourth_power_bound_transfer) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    combined_parameter_bound prime_residue_bound_of_binary_bound d q t ≤ AbcStatement_1.tower_1 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) := by
  have h := hD d q t hq
  refine (hT d q t hq h (hA d q t hq h) (hS d q t hq h (hK d q t hq h))).trans (tower_monotone 3 ?_)
  have := hB d q t
  omega

theorem prime_ideal_bound_of_uniform_card (hD : twice_parameter_bound_le_pow) (hK : model_height_condition) (hS : filtered_model_lift_transfer) (hB : basic_arithmetic_hypothesis) (hM : model_height_condition_mono)
    (hF : prime_ideal_bound_of_uniform_cardinality) (hA : fourth_power_bound_1) (hT : fourth_power_bound_transfer) (hC : uniform_cardinality_bound DifferentialHypotheses prime_residue_bound_of_binary_bound) {q : ℕ}
    (hq : 3 ≤ q) (d t : ℕ) :
    prime_ideal_bound_condition_2 d q (1 / (t + 1)) (AbcStatement_1.tower_1 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (residue_bound_le_tower hD hK hS hB hA hT hq d t)) (hF _ hC d q t hq)

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
