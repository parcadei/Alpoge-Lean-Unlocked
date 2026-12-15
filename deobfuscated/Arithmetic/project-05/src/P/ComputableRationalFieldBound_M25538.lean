import P.NaturalBoundOfReciprocalInequalities_M09448
import P.SzpiroConstantConditionInitialGrowthBo_M52474
import P.MvPolynomialBoundOfExplicitConstants_M09244
import P.ExplicitPrimePolynomialBound_M55446

namespace w_arith.NatBounds.SzpiroConjecture_1

open Corollaries_1 ArithmeticLogBounds RationalSubfield

def height_parameter (_ : Unit) :=
  (initial_growth_bound, sequence_threshold, szpiro_bound_of_unary_function,
    szpiro_index_threshold, szpiro_recursive_growth_bound, iterated_parameter_bound,
    final_growth_bound, szpiro_bound_of_binary_function, szpiroFieldSharpConst_1,
    szpiro_auxiliary_bound, szpiro_degree_bound_at_index, szpiro_degree_bound)

def diagonal_parameter (_ : Unit) :=
  (IntegralModel.polynomial_degree_threshold_2, IntegralModel.polynomial_global_bound, IntegralModel.polynomial_stage_bound,
    IntegralModel.polynomial_height_bound_4, IntegralModel.prime_estimate_degree_bound, IntegralModel.degree_parameter_bound_of_binary_function,
    IntegralModel.integral_extension_bound_2, IntegralModel.polynomial_coefficient_bound_2, IntegralModel.polynomial_size_bound_3,
    IntegralModel.polynomial_degree_bound_of_function, polynomial_part_aux_bound, prime_set_index_bound)

def logarithmic_parameter (_ : Unit) :=
  (degree_majorant_1, polynomial_search_bound, extension_height_bound_4,
    degree_majorant, prime_degree_cutoff_1, curve_height_cutoff,
    weierstrass_search_bound, weierstrass_count_bound_1, field_height_bound_2,
    NumberFieldPolynomials_4.specialized_growth_bound, NumberFieldPolynomials_4.diagonal_growth_bound_3, NumberFieldPolynomials_4.diagonal_bound_1)

def polynomial_parameter (_ : Unit) :=
  (power_nonresonance.uniform_basis_bound_parameter, power_nonresonance.polynomial_family_size_bound_1, power_nonresonance.polynomial_count_bound,
    power_nonresonance.polynomial_pair_bound_1, uniform_support_bound, uniform_polynomial_cutoff,
    cubic_discriminant_bound, prime_polynomial_cutoff, prime_exponent_bound_1,
    polynomial_bound_constant, prime_degree_height_bound, integral_degree_bound_2)

def arithmetic_parameter (_ : Unit) :=
  (prime_coefficient_cutoff, prime_family_index_bound, finite_prime_threshold,
    prime_family_bound, prime_family_bound_1, polynomial_prime_cutoff,
    indexed_field_bound, indexed_degree_bound, elliptic_height_bound,
    elliptic_complexity_bound, uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1.primitive_recursive_degree_bound, PrimeExponentialSum.prime_bound_by_degree_and_size)

def nonresonance_parameter (_ : Unit) :=
  (PrimeExponentialSum.prime_stage_bound)

theorem computable_logarithmic_height_bound :
    Computable fun p : ℕ × ℕ × ℕ => logarithmic_height_bound p.1 p.2.1 p.2.2 :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
    (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 2)).to_comp
    (FinitePolynomialEstimates.ExplicitInequalities_1.computable_parameter_and_polynomial_bounds.2.1.comp .fst (Computable.snd.comp .snd))

theorem computable_rational_height_bound :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => rational_height_bound_2 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_arithmetic_complexity_bound ExplicitConstantsForm_1.primrec_degree_step_bound.to_comp

theorem computable_rational_field_bound :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => rational_field_bound p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_combined_arithmetic_bound_2 ExplicitConstantsForm_1.primrec_sharp_constant.to_comp

theorem computable_specialized_growth_bound : Computable (NumberFieldPolynomials_4.specialized_growth_bound rational_height_bound_2) :=
  (NumberFieldPolynomials_4.computable_growth_bounds computable_rational_height_bound).2.1

theorem computable_diagonal_bound : Computable (NumberFieldPolynomials_4.diagonal_bound_1 rational_field_bound) :=
  (NumberFieldPolynomials_4.computable_growth_bounds computable_rational_field_bound).1

theorem computable_nonresonance_bound :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      power_nonresonance.polynomial_count_bound logarithmic_height_bound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (power_nonresonance.prime_polynomial_local_condition_holds _ computable_logarithmic_height_bound).1

theorem computable_iterated_nonresonance_bound :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      power_nonresonance.uniform_basis_bound_parameter rational_field_bound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  power_nonresonance.ideal_growth_condition_holds _ computable_rational_field_bound

theorem computable_szpiro_bound_1 : Computable (szpiro_bound_of_unary_function ExplicitConstantsForm_1.integerConstant_1) :=
  (dedekind_ideal_condition_holds_5 _ ExplicitConstantsForm_1.primrec_integer_constant.to_comp).2.2.1

theorem ConstantComputable_1 : Computable₂ (szpiroFieldSharpConst_1 ExplicitConstantsForm_1.sharpConstant_1) :=
  (dedekind_norm_condition_holds _ ExplicitConstantsForm_1.primrec_sharp_constant.to_comp).2.1

end w_arith.NatBounds.SzpiroConjecture_1
