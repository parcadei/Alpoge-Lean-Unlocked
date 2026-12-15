import P.ModelHeightCondition_M51804

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart

private theorem geometric_sum_le_two_pow {k n : ℕ} (h : 2 * k ≤ n) :
    2 * (4 ^ k - 1) ≤ 2 ^ (n + 1) := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hle : 2 ^ (2 * k) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  rw [pow_succ]
  omega

theorem core_arithmetic_criterion : twice_parameter_bound_le_pow := by
  intro d q t _
  unfold degree_growth_bound_5 degree_growth_bound_2 ridout_form_condition.ValuationOperatorBounds.pow_four_half_size_sub_one ridout_form_condition.ValuationOperatorBounds.add_four
  calc 2 * (4 ^ ((degree_growth_parameter_bound_1 q t + (q + 4) + 1) / 2) - 1)
      ≤ 2 ^ (degree_growth_parameter_bound_1 q t + q + 5 + 1) := geometric_sum_le_two_pow (by omega)
    _ ≤ 2 ^ (d + q + degree_growth_parameter_bound_1 q t + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
