import P.NumberFieldMeasureHypothesis_M92620

namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open w_arith.AllDegreesForm_1.EquivariantRadialContraction

theorem prime_condition_of_finite_support (assemble : local_prime_bounds) (le : has_finite_prime_support) (valuation_implication : measure_prime_ideal_bound) : prime_pair_weight_bound_1 :=
  assemble le valuation_implication

theorem prime_hypothesis_of_good_reduction (assemble : prime_degree_reduction) (prime_natural_bound_1 : prime_indexed_map_preserves_inf) (summable : number_field_measure_hypothesis)
    (h_arg_7079 : number_field_measure_hypothesis → number_field_prime_condition_71) (sup : number_field_measure_hypothesis → is_unramified_prime)
    (inf : prime_indexed_map_preserves_inf → number_field_measure_hypothesis → is_ramified_prime) (lower : number_field_measure_hypothesis → has_good_reduction_1) (valuation_implication : measure_prime_ideal_bound) :
    number_field_prime_hypothesis_2 :=
  assemble (sup summable) (inf prime_natural_bound_1 summable) (lower summable) valuation_implication (h_arg_7079 summable)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
