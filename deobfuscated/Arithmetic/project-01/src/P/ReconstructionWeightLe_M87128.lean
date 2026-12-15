import P.BoundOfDisjointPrimeSupports_M05467
import P.ComputableFieldExtensionBound_M61879

namespace w_arith.NatBounds.CommonModulusApproximation_1

open w_arith.V.EffectiveForm_1 w_arith.AbelianHeights_1

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : Num_100 H)
include h

theorem core_growth_le_iterate (hx : x ≤ H^[n] b) :
    pairing_bound x ≤ H^[n + 5] b := by
  unfold pairing_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.pow_le_span_bounded_monomials

theorem recursive_bound_le_iterate {G : ℕ → ℕ} (hG : growth_condition_for_two_sequences H b 13 G) (hx : x ≤ H^[n] b) :
    succ_at_double G x ≤ H^[n + 18] b := by
  unfold succ_at_double
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hG | apply h.lev_100
    | apply h.mat_101

theorem reconstruction_weight_le (hx : x ≤ H^[n] b) :
    local_reconstruction_weight x ≤ H^[n + 6] b := by
  unfold local_reconstruction_weight
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials

theorem polynomial_growth_le_iterate (hx : x ≤ H^[n] b) :
    local_reconstruction_polynomial_degree_bound x ≤ H^[n + 7] b := by
  unfold local_reconstruction_polynomial_degree_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem paired_growth_le_iterate {G₁ : ℕ → ℕ} (hG₁ : growth_condition_for_two_sequences H b 10 G₁) {G₂ : ℕ → ℕ} (hG₂ : growth_condition_for_two_sequences H b 10 G₂) {T : ℕ → ℕ}
    (hT : growth_condition_for_two_sequences H b 21 T) (hx : x ≤ H^[n] b) :
    combined_growth_bound_3 G₁ G₂ T x ≤ H^[n + 145] b := by
  unfold combined_growth_bound_3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hG₁ | apply hG₂ | apply hT
    | apply reconstruction_weight_le h | apply polynomial_growth_le_iterate h | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem polynomial_size_cutoff_le_iterate_add_six (hx : x ≤ H^[n] b) :
    polynomial_size_cutoff_1 x ≤ H^[n + 6] b := by
  unfold polynomial_size_cutoff_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials

theorem polynomial_degree_bound_le_shifted_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    separating_element_degree_bound x y ≤ H^[n + 12] b := by
  unfold separating_element_degree_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply polynomial_size_cutoff_le_iterate_add_six h
    | apply h.lev_100 | apply h.mat_101

theorem binary_polynomial_bound_le_iterate {T : ℕ → ℕ} (hT : growth_condition_for_two_sequences H b 21 T) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    iterated_degree_bound_of_nat_map T x y ≤ H^[n + 39] b := by
  unfold iterated_degree_bound_of_nat_map
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hT
    | apply polynomial_degree_bound_le_shifted_iterate h | apply h.lev_100 | apply h.mat_101

theorem primitive_growth_le_iterate {G : ℕ → ℕ} (hG : growth_condition_for_two_sequences H b 13 G) (hx : x ≤ H^[n] b) :
    generator_stage_bound G x ≤ H^[n + 34] b := by
  unfold generator_stage_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hG | apply h.lev_100
    | apply h.mat_101

theorem joint_degree_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polynomial_variable_bound x y ≤ H^[n + 29] b := by
  unfold polynomial_variable_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply polynomial_size_cutoff_le_iterate_add_six h
    | apply polynomial_degree_bound_le_shifted_iterate h | apply h.lev_100 | apply h.mat_101

theorem coefficient_growth_le_iterate {T : ℕ → ℕ} (hT : growth_condition_for_two_sequences H b 21 T) {C : ℕ → ℕ} (hC : growth_condition_for_two_sequences H b 37 C)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    two_function_iteration_bound T C x y ≤ H^[n + 109] b := by
  unfold two_function_iteration_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hT | apply hC
    | apply joint_degree_le_iterate h | apply polynomial_degree_bound_le_shifted_iterate h | apply h.lev_100 | apply h.mat_101

theorem unary_bound_le_iterate (hx : x ≤ H^[n] b) :
    packing_scale_1 x ≤ H^[n + 6] b := by
  unfold packing_scale_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem core_bound_le_iterate_1 (hx : x ≤ H^[n] b) :
    fueter_polya_degree_bound_1 x ≤ H^[n + 19] b := by
  unfold fueter_polya_degree_bound_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply unary_bound_le_iterate h
    | apply h.lev_100 | apply h.mat_101

theorem binary_bound_le_iterate_1 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    packing_index_2 x y ≤ H^[n + 27] b := by
  unfold packing_index_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply core_bound_le_iterate_1 h
    | apply h.lev_100 | apply h.mat_101

theorem parameter_bound_le_iterate_1 {T : ℕ → ℕ → ℕ} (hT : iterated_growth_condition_1 H b 51 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : iterated_growth_condition_1 H b 121 k₁)
    (hx : x ≤ H^[n] b) :
    threshold_index T k₁ x ≤ H^[n + 180] b := by
  unfold threshold_index
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hT | apply hk₁ | apply h.lev_100

theorem parameter_growth_le_iterate {C₀ : ℕ → ℕ} (hC₀ : growth_condition_for_two_sequences H b 28 C₀) {T : ℕ → ℕ → ℕ} (hT : iterated_growth_condition_1 H b 48 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : iterated_growth_condition_1 H b 118 k₁) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    iterated_parameter_bound_1 C₀ T k₁ x y ≤ H^[n + 215] b := by
  unfold iterated_parameter_bound_1
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hC₀
    | apply hT | apply hk₁ | apply parameter_bound_le_iterate_1 h | apply h.lev_100 | apply h.mat_101

theorem composite_growth_condition {T : ℕ → ℕ → ℕ} (hT : iterated_growth_condition_1 H b 45 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : iterated_growth_condition_1 H b 115 k₁)
    {p₀ : ℕ → ℕ → ℕ} (hp₀ : iterated_growth_condition_1 H b 6 p₀) {C₀ : ℕ → ℕ} (hC₀ : growth_condition_for_two_sequences H b 25 C₀) {p₁ : ℕ → ℕ}
    (hp₁ : growth_condition_for_two_sequences H b 6 p₁) {k' : ℕ → ℕ → ℕ} (hk' : iterated_growth_condition_1 H b 33 k') (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    reconstruction_degree_bound_1 T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 846] b := by
  unfold reconstruction_degree_bound_1
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hT
    | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply parameter_bound_le_iterate_1 h
    | apply parameter_growth_le_iterate h | apply h.lev_100 | apply h.mat_101

theorem nested_growth_condition {B : ℕ → ℕ} (hB : growth_condition_for_two_sequences H b 13 B) {T : ℕ → ℕ → ℕ} (hT : iterated_growth_condition_1 H b 42 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : iterated_growth_condition_1 H b 112 k₁) {p₀ : ℕ → ℕ → ℕ} (hp₀ : iterated_growth_condition_1 H b 3 p₀) {C₀ : ℕ → ℕ}
    (hC₀ : growth_condition_for_two_sequences H b 22 C₀) {p₁ : ℕ → ℕ} (hp₁ : growth_condition_for_two_sequences H b 3 p₁) {k' : ℕ → ℕ → ℕ} (hk' : iterated_growth_condition_1 H b 30 k')
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    combined_threshold_bound B T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 865] b := by
  unfold combined_threshold_bound
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hB
    | apply hT | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply composite_growth_condition h
    | apply h.lev_100 | apply h.mat_101

theorem binary_primitive_bound_le_iterate {B : ℕ → ℕ} (hB : growth_condition_for_two_sequences H b 10 B) {G : ℕ → ℕ} (hG : growth_condition_for_two_sequences H b 10 G)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    combined_recursive_degree_threshold B G x y ≤ H^[n + 868] b := by
  unfold combined_recursive_degree_threshold
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hB
    | apply hG | apply nested_growth_condition h | apply binary_polynomial_bound_le_iterate h
    | apply recursive_bound_le_iterate h | apply coefficient_growth_le_iterate h | apply primitive_growth_le_iterate h
    | apply core_bound_le_iterate_1 h | apply binary_bound_le_iterate_1 h

theorem automorphy_bound_le_iterate {extended_automorphy_subgroup : ℕ → ℕ} (h_loc_2815 : growth_condition_for_two_sequences H b 148 extended_automorphy_subgroup) {J₀ : ℕ → ℕ → ℕ} (hJ₀ : iterated_growth_condition_1 H b 871 J₀)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    automorphy_index_bound extended_automorphy_subgroup J₀ x y ≤ H^[n + 1176] b := by
  unfold automorphy_index_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h_loc_2815 | apply hJ₀ | apply h.lev_100
    | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem binary_recursive_bound_le_iterate {B : ℕ → ℕ} (hB : growth_condition_for_two_sequences H b 7 B) {G : ℕ → ℕ} (hG : growth_condition_for_two_sequences H b 7 G)
    {G₁ : ℕ → ℕ} (hG₁ : growth_condition_for_two_sequences H b 7 G₁) {G₂ : ℕ → ℕ} (hG₂ : growth_condition_for_two_sequences H b 7 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    field_extension_growth_bound B G G₁ G₂ x y ≤ H^[n + 1179] b := by
  unfold field_extension_growth_bound
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply hB | apply hG | apply hG₁ | apply hG₂
    | apply automorphy_bound_le_iterate h | apply paired_growth_le_iterate h | apply recursive_bound_le_iterate h
    | apply binary_primitive_bound_le_iterate h

theorem polynomial_growth_le_iterate_1 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    polynomial_pair_degree_bound x y z ≤ H^[n + 140] b := by
  have step : ∀ c, growth_bound c ≤ H^[6] c := fun c => by
    have hc : c ≤ H^[0] c := le_rfl
    unfold growth_bound
    repeat' with_reducible first
      | exact h.up hc (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
      | apply h.pow_le_span_bounded_monomials
  refine h.up (h.le_iterate_of_step_le_iterate 6 (i := n + 5) (n := 20) (x := fun j => growth_bound^[j] (x + y + z + 2)) ?_ fun j _ => ?_)
    (by omega)
  · exact h.lev_100 (h.up (h.lev_100 (h.lev_100 hx hy) (h.up hz (by omega))) (by omega))
      (parameter_expression_le_pow h (by decide) (by omega))
  · rw [Function.iterate_succ_apply']
    exact step _

theorem polynomial_degree_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (wed_100 : v ≤ H^[n] b) :
    polynomial_degree_bound_of_parameters x y z u v ≤ H^[n + 31] b := by
  unfold polynomial_degree_bound_of_parameters
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem binary_growth_le_thirty_six_more_iterates (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    packing_parameter x y ≤ H^[n + 36] b := by
  unfold packing_parameter
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply polynomial_degree_bound_le_iterate h
    | apply h.mat_101

end w_arith.NatBounds.CommonModulusApproximation_1
