import P.ModelHeightCondition_M51804

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition w_arith.E.finite_set_log_bound

theorem core_bound_le_tower (hD : twice_parameter_bound_le_pow) (hK : model_height_condition) (hS : filtered_model_lift_transfer) (hT : auxiliary_arithmetic_condition)
    (hB : basic_arithmetic_hypothesis) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    polynomial_matrix_block_bound d q t ≤ AbcStatement_1.tower_1 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) := by
  have h := hD d q t hq
  exact (hT d q t hq (hS d q t hq h (hK d q t hq h))).trans (tower_monotone 9 (hB d q t))

theorem prime_ideal_bound_of_tower (hD : twice_parameter_bound_le_pow) (hK : model_height_condition) (hS : filtered_model_lift_transfer) (hT : auxiliary_arithmetic_condition)
    (hB : basic_arithmetic_hypothesis) (hM : model_height_condition_mono) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ)
    (hF : prime_ideal_bound_condition_2 d q (1 / (t + 1)) (polynomial_matrix_block_bound d q t)) :
    prime_ideal_bound_condition_2 d q (1 / (t + 1)) (AbcStatement_1.tower_1 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (core_bound_le_tower hD hK hS hT hB hq d t)) hF

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
