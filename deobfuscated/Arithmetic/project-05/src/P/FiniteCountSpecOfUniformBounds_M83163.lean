module
public import P.ComputableCardinalityBound_M46566

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

theorem finite_count_spec_of_uniform_bounds (h₁ : finite_search_condition_1) (h₂ : fermat_exponent_cutoff)
    (h₃ : finite_computability_condition) (h₄ : finite_enumeration_complete) (h₅ : finite_search_condition_2)
    (h₆ : finite_check_correct) (h₇ : effective_finite_count_threshold) {K : ℕ → ℕ} {κ C : ℕ}
    (hK : growth_bound_condition K) (hN : primitive_zero_sum_radical_bound_1 4 κ C) :
    finite_search_threshold (computable_cardinality_bound_1 (K 0) κ C) :=
  h₇ h₁ h₂ h₃ h₄ h₅ h₆ K κ C hK hN

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
