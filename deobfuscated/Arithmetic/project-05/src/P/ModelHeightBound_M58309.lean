import P.ModelHeightCondition_M51804

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition w_arith.E.finite_set_log_bound

private theorem twenty_le_parameter_bound (q t : ℕ) (hq : 3 ≤ q) : 20 ≤ degree_growth_parameter_bound_1 q t := by
  unfold degree_growth_parameter_bound_1 six_mul_shifted_parameter_product
  calc (20 : ℕ) ≤ 6 * 1 * 4 * 1 := by norm_num
    _ ≤ 6 * (t + 1) * (q + 1) * (ValuationOperatorBounds.polynomial_size_bound_add_three q + 1) := by gcongr <;> omega

theorem model_height_bound : model_height_condition := by
  intro d q t hq hm
  have hl : degree_growth_parameter_bound_1 q t ≤ degree_growth_bound_2 d q t := by unfold degree_growth_bound_2; omega
  have hq' : q ≤ degree_growth_bound_2 d q t := by unfold degree_growth_bound_2; omega
  have hy : 20 ≤ degree_growth_bound_2 d q t := (twenty_le_parameter_bound q t hq).trans hl
  have n := @nat_bound_of_large_parameter 0 (degree_growth_bound_2 d q t) hy
  have L : rooted_direction_relation 0 (degree_growth_bound_2 d q t) 0 (degree_growth_parameter_bound_1 q t) := filtered_model_lift_of_le_pow (hl.trans Nat.lt_two_pow_self.le)
  have Q : rooted_direction_relation 0 (degree_growth_bound_2 d q t) 0 q := filtered_model_lift_of_le_pow (hq'.trans Nat.lt_two_pow_self.le)
  have A : rooted_direction_relation 0 (degree_growth_bound_2 d q t) 4 (ValuationOperatorBounds.polynomial_size_bound_8 q + 2) :=
    (((n 7).mul Q).add (n 39)).hei_100 (by unfold ValuationOperatorBounds.polynomial_size_bound_8 ValuationOperatorBounds.add_four ValuationOperatorBounds.polynomial_degree_growth_bound_1; omega)
  have M : rooted_direction_relation 0 (degree_growth_bound_2 d q t) 6 (degree_growth_bound_5 q t) := filtered_model_lift_of_le_pow (by omega)
  have S : rooted_direction_relation 0 (degree_growth_bound_2 d q t) 6 (2 ^ (2 * degree_growth_bound_5 q t)) := Nat.pow_le_pow_right two_pos hm
  have T := (n 8).mul ((M.add (n 1)).pow 2)
  exact (((((n 2).mul (T.mul (L.add A))).add (n 1)).up.compare_scaled_points S).hei_100
    (core_size_succ_le_pow (2 * degree_growth_bound_5 q t) (2 * (8 * (degree_growth_bound_5 q t + 1) ^ 2 * (degree_growth_parameter_bound_1 q t + (ValuationOperatorBounds.polynomial_size_bound_8 q + 2)))))).mono
    (by decide)

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
