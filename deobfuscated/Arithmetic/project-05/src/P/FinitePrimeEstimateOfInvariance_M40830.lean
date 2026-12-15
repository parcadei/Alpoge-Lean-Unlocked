module
public import P.FilteredFinsetCondition_M01028
public import P.TopologicalBoundCondition_M85562

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

theorem finite_prime_estimate_of_invariance {c : ℕ → ℕ → ℕ} (hc : consecutive_product_radical_bound c)
    (h_loc_20798 : effective_prime_square_selection) (h_arg_2069 : large_prime_square_density) (h_loc_16225 : squarefree_radical_bound)
    (h_arg_12170 : dense_finset_interval_condition) (h_loc_5159 : exists_subset_prod_fourth_pow_le) (h_loc_6431 : effective_gap_count_bound)
    (h_loc_18763 : prime_count_condition_3) (h_arg_3393 : squarefree_gap_condition) (hInv : finite_prime_set_condition)
    (h_arg_9990 : finite_prime_configuration) (h_loc_2019 : periodic_count_error)
    (h_arg_461 : real_estimate_condition_2) (h_loc_19796 : real_bound) (h_le_527 : finite_prime_set_condition_1)
    (h_loc_693 : shifted_large_prime_square_count_bound) (h_arg_1019 : squarefree_gap_frequency_cauchy) (h_arg_10377 : filter_cardinality_condition)
    (h_loc_5482 : squarefree_mean_formula) (h_loc_667 : squarefree_gap_tail_decomposition) (h_arg_2118 : squarefree_gap_tail_bound)
    (h_arg_11612 : squarefree_gap_average_convergence) (h_arg_7610 : filtered_count_condition) :
    topological_bound_condition c := by
  have h_loc_23589 := h_arg_10377 h_loc_18763
  have h_loc_1424 := h_arg_9990 c (h_loc_6431 c (h_loc_20798 c hc h_arg_2069 h_loc_16225 h_arg_12170 h_loc_5159) h_loc_18763 h_arg_3393 hInv)
  have h_loc_17804 := h_arg_11612 c (h_loc_667 h_loc_5482 h_loc_23589) (h_arg_2118 c h_loc_1424 h_le_527 h_loc_23589 hInv)
    (h_arg_1019 h_loc_2019 h_arg_461 (h_loc_19796 h_le_527 h_loc_693))
  intro a A hA hAa
  exact h_arg_7610 (prime_sum_bound_2 A) (prime_iteration_bound c a) fun j N N' h₁ h₂ => h_loc_17804 a A hA hAa j N N' h₁ h₂

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
