import P.PolynomialExpressionBoundMapOfMonomial_M31974
import P.TsumWeightEqProductGeometric_M30113
import P.MapWittHeadTail_M22150

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints

theorem prime_weight_summability (p : ℕ) [Fact p.Prime] : monomial_weight_sum_inequality p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hx⟩ := multivariate_polynomial_hypothesis_3.exists_positive_root_of_half
    (N := p ^ 2 ^ l) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_diff, h_loc_6922⟩ := multivariate_polynomial_hypothesis_3.monomial_weight_sum_bound_2 p (s := s) (m := 2 ^ l) hx1
  exact ⟨x, hx0, hx1, hx, h_diff, h_loc_6922, fun i y =>
    ⟨multivariate_polynomial_hypothesis_3.scaled_monomial_weight_tail_le_four_mul_total p s l hx i y,
      multivariate_polynomial_hypothesis_3.scaled_monomial_weight_bound p s l hl hx1 hx i y⟩⟩

theorem prime_submodule_condition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    prime_characteristic_field_condition p K :=
  multivariate_polynomial_hypothesis_3.weighted_relation_of_local_pole_data p K

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
