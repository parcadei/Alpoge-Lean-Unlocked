import P.PolynomialComputability_M83964
import P.ArithmeticDegreeBoundSpec_M91550
import P.ComputableTripleFst_M33380
import P.SpecializeConstEqSq_M75007

namespace w_arith.D

def combined_growth_bound_1 : ℕ → ℕ → ℕ → ℕ := auxiliary_integer_bound arithmetic_degree_bound

theorem independent_sum_growth : independent_sum_pair_condition combined_growth_bound_1 := independent_sum_pair_auxiliary_bound arithmetic_degree_bound_spec

theorem stable_lift_of_fibre_and_high : exists_uniform_sharp_mordell_bound := number_field_condition_of_bound arithmetic_degree_bound_spec

private theorem computable_arithmetic_degree_bound :
    Computable fun q : ℕ × ℕ × ℕ => arithmetic_degree_bound q.1 q.2.1 q.2.2 := by
  unfold arithmetic_degree_bound
  exact coeff_mul_sub_extremes_mem (computable_const_nat 100) (cartier_operator_pow_sub_pow (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem Computable.fst (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)) (computable_const_nat 2)) (computable_const_nat 3))

theorem arithmetic_computability_criterion : effective_mordell_sharp :=
  computable_condition_of_ternary_map arithmetic_degree_bound_spec arithmetic_computability_condition_holds computable_arithmetic_degree_bound

theorem number_field_polynomial_data_property : NumberFieldPolynomialData.exists_sharp_mordell_bound := number_field_bound_of_prime_case arithmetic_degree_bound_spec

theorem polynomial_data_computable : NumberFieldPolynomialData.exists_computable_sharp_mordell_bound :=
  computable_bound_of_prime_case arithmetic_degree_bound_spec arithmetic_computability_condition_holds computable_arithmetic_degree_bound

end w_arith.D
