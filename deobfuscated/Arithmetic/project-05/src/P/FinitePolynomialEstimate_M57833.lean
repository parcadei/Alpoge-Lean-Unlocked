import P.ComputablePolynomialDegreeEstimate_M90615
import P.FlatBoundOfSurjectiveTests_M78070
import P.ZeroFamilyAdmissible_M37779
import P.BlockSizeSpec_M62478
import P.ToricDedekindCorollary_M55729

namespace w_arith.ridout_form_condition.ValuationOperatorBounds

theorem prime_ideal_bound_of_three_le {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    prime_ideal_bound_condition_2 d q (1 / (t + 1))
      (matrix_block_bound combined_polynomial_bound_1 E.constantZero_1 blockSize_1 (polynomial_size_bound_add_three q) (pow_four_half_size_sub_one q) (polynomial_complexity_bound_9 q) d q t) :=
  matrix_coordinate_polynomial_bound zero_family_admissible block_size_spec (computable_polynomial_degree_estimate q) hq d t

theorem finite_polynomial_estimate_1 : FinitePolynomialEstimates.exists_nonneg_prime_ideal_bound := fun _ t hq =>
  ⟨_, Nat.cast_nonneg _, prime_ideal_bound_of_three_le hq 1 t⟩

theorem four_term_integer_condition : Corollaries_1.four_term_relation.prime_count_hypothesis := FinitePolynomialEstimates.four_term_relation_of_prime_condition finite_polynomial_estimate_1

theorem corollary_dedekind_field_property : Corollaries_1.differential_exactness_dedekind_property := FinitePolynomialEstimates.toric_dedekind_corollary finite_polynomial_estimate_1

theorem four_term_prime_condition : Corollaries_1.four_term_relation.local_prime_polynomial_condition :=
  FinitePolynomialEstimates.four_term_prime_bound finite_polynomial_estimate_1

theorem four_term_integer_relation : Corollaries_1.four_term_relation.uniform_prime_polynomial_bound :=
  FinitePolynomialEstimates.four_term_integer_bound finite_polynomial_estimate_1

end w_arith.ridout_form_condition.ValuationOperatorBounds
