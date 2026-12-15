module
public import P.UniformModelCondition_M38986

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem arithmetic_bound_of_analytic_estimates (hAn : matrix_function_bound_1) (h_loc_622 : analytic_number_field_condition_2)
    (h_arg_3595 : number_field_measure_of_matrix_bound) (h_arg_11279 : arithmetic_height_of_smooth_extension)
    (hQP : differential_continuity_condition_9) (h_loc_392 : smooth_extension_condition) (h_loc_17475 : model_measure_condition)
    (h_loc_24024 : map_is_prime_of_embedding_change) (h_loc_5482 : prime_eq_of_equal_transcendence_degree) (h_arg_12297 : finite_rank_measure_of_even_level)
    (h_loc_22327 : finite_rank_measure_genus_zero) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    finite_rank_measure_condition_1 g M hM := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact h_loc_22327 M hM
  · exact h_arg_12297 hAn h_loc_622 (h_arg_3595 hAn) (h_arg_11279 hAn hQP h_loc_392 h_loc_17475) h_loc_24024 h_loc_5482 g M hM hg
      (Nat.le_of_dvd hM h2) h2

theorem arithmetic_bound_of_analytic_estimates_1 (hAn : matrix_function_bound_1) (h_loc_622 : analytic_number_field_condition_2)
    (h_arg_3595 : number_field_measure_of_matrix_bound) (h_arg_11279 : arithmetic_height_of_smooth_extension)
    (hQP : differential_continuity_condition_9) (h_loc_392 : smooth_extension_condition) (h_loc_17475 : model_measure_condition)
    (h_loc_24024 : map_is_prime_of_embedding_change) (h_loc_5482 : prime_eq_of_equal_transcendence_degree) (h_arg_12297 : finite_rank_measure_of_even_level)
    (h_loc_22327 : finite_rank_measure_genus_zero) (hRI : uniform_model_number_field_measure_hypothesis)
    (h_arg_12846 : arithmetic_measure_condition_2) : algebraic_linear_relation_condition :=
  hRI (fun _ => ⟨2, two_pos, fun M hM height_ratio_le =>
    arithmetic_bound_of_analytic_estimates hAn h_loc_622 h_arg_3595 h_arg_11279 hQP h_loc_392 h_loc_17475 h_loc_24024 h_loc_5482 h_arg_12297 h_loc_22327
      _ M hM height_ratio_le⟩) h_arg_12846

theorem measure_bound_of_analytic_estimates (hAn : matrix_function_bound_1) (h_loc_622 : analytic_number_field_condition_2)
    (h_arg_3595 : number_field_measure_of_matrix_bound) (h_arg_11279 : arithmetic_height_of_smooth_extension)
    (hQP : differential_continuity_condition_9) (h_loc_392 : smooth_extension_condition) (h_loc_17475 : model_measure_condition)
    (h_loc_24024 : map_is_prime_of_embedding_change) (h_loc_5482 : prime_eq_of_equal_transcendence_degree) (h_arg_12297 : finite_rank_measure_of_even_level)
    (h_loc_22327 : finite_rank_measure_genus_zero) (h_arg_1285 : arithmetic_measure_condition_1)
    (h_arg_9461 : uniform_model_number_field_measure_condition) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    uniform_degree_condition_1 g M hM :=
  h_arg_1285 hAn h_loc_622 g M hM
    (arithmetic_bound_of_analytic_estimates hAn h_loc_622 h_arg_3595 h_arg_11279 hQP h_loc_392 h_loc_17475 h_loc_24024 h_loc_5482 h_arg_12297 h_loc_22327
      g M hM h2)
    (h_arg_9461 (h_arg_3595 hAn) g M hM)

end w_arith.AbelianHeights_1
