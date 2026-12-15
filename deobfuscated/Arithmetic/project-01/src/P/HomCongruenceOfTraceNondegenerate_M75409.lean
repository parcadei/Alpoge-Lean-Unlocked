import P.ExistsScalarTransformOfHomogeneous_M13202
import P.AbelianEmbeddingCondition_M15994

namespace w_arith.NatBounds.NaturalBounds
open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.RealPolynomialCoordinates w_arith.V.EffectiveForm_1 w_arith.NatBounds.CommonModulusApproximation_1 w_arith.NatBounds.FiniteEnumeration_12
open w_arith.NatBounds.ArithmeticEstimates NumberFieldEmbeddings_1
open scoped Nat

noncomputable def hom_congruence_of_trace_nondegenerate (g n : ℕ) : ℕ :=
  8 * derived_family_bound period_matrix_auxiliary_degree_bound (8 * g) n * (combined_dimension_genus_growth_bound (8 * g) * combined_dimension_genus_growth_bound (8 * g))

theorem trace_constant_pos (g n : ℕ) : 0 < hom_congruence_of_trace_nondegenerate g n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (ackermann_parameter_bound _ n).1) (Nat.mul_pos (uniform_level_height_and_theta_degree_bounds _).1 (uniform_level_height_and_theta_degree_bounds _).1)

theorem uniform_threshold_bounds_log_square : uniform_threshold_bounds (fun g => combined_dimension_genus_growth_bound g * combined_dimension_genus_growth_bound g) fun g M => dimension_level_bound g M :=
  (real_logarithm_bound (dedekind_arithmetic_condition_holds_5 bound_index.pow_dvd_of_mem_sup_span bound_index.homogeneous_ideal_dependence bound_index.form smooth_local_coordinates_exist number_ring_factorization_holds
    (dedekind_arithmetic_condition_holds_3 bound_index.pow_dvd_of_mem_sup_span smooth_local_coordinates_exist) (dedekind_ideal_bound_holds bound_index.number_field_extension_condition_holds_9 (affine_function_field_property smooth_local_coordinates_exist)))
    dedekind_ideal_estimate_holds dedekind_log_bound_1 _ _ _ _ _ uniform_level_height_and_theta_degree_bounds (fun g => (uniform_level_height_and_theta_degree_bounds g).1) fun g M hM hd =>
      auxiliary_property_holds g M hM ((uniform_level_height_and_theta_degree_bounds g).2 M hM hd).2.2.2.2.1).mono log_factorial_height_bound

theorem prime_power_window_aux_bounds {H : ℕ → ℕ} (h : Num_100 H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ)
    {R : ℕ → ℕ → ℕ} (hR : R g n = 8 * M₁ (8 * g) n *
      (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g) * (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g)))) :
    abelian_embedding_factorial_bound R C₁ g n d + (N (8 * g) (R g n) * (δ (8 * g) (R g n))! ^ (6 * (8 * g)) +
      16 * (2 * (8 * g + 1)!) ^ (8 * g)) + 1 ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.apply_le_iterate_succ (h.lev_100 hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  have hR' : R g n ≤ H^[30] (g + n + d) := by
    rw [hR]
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply two hM | apply growth_of_pointwise_le h h₁
      | apply growth_of_pointwise_le h h₂ | apply growth_of_pointwise_le h h₃ | apply h.mat_101
  have hS : g + R g n + d ≤ H^[32] (g + n + d) :=
    h.lev_100 (i := 31) (h.lev_100 (i := 30) (h.up hg (by omega)) hR') (h.up hd (by omega))
  have hD : IdealMatrices.number_field_degree_bound (g + R g n + d) ≤ H^[100] (g + n + d) := by
    unfold IdealMatrices.number_field_degree_bound
    repeat' with_reducible first
      | exact h.up hS (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
      | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le
  unfold abelian_embedding_factorial_bound IdealMatrices.integral_degree_cutoff
  generalize IdealMatrices.number_field_degree_bound (g + R g n + d) = D at hD
  generalize R g n = r at hR'
  clear hR hS
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply two hN | apply two hδ
    | apply growth_of_pointwise_le h hC | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le

theorem matrix_bound_add_level_bound_succ_le_ack (g n d : ℕ) : abelian_embedding_factorial_bound hom_congruence_of_trace_nondegenerate (fun t => ack 23 (t + 5)) g n d +
    dimension_level_bound (8 * g) (hom_congruence_of_trace_nondegenerate g n) + 1 ≤ ack 28 (g + n + d + 5) := by
  have hN := arithmetic_spec
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (norm_le_twice_error (m := 25) (by omega) _)
  rw [Nat.add_comm _ 5]
  exact (ackermann_iterate_absorption (m := 26) (by omega) (prime_power_window_aux_bounds (C₁ := fun t => ack 23 (t + 5)) (prime_power_window_ack (by omega))
    (fun g n => up (arithmetic_bound_le_ack growth_bound_le_ackermann g n) (by omega))
    (fun g M => up ((computable_uniform_bounds.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (core_arithmetic_estimate g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) natural_growth_bound_2 tower_constants_comparison_with_ack
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (tower_constants_comparison_with_ack g) (by omega)) (fun t => up le_rfl (by omega)) g n d rfl) (by omega)).trans
      (iterate_ack_le_succ 27 5 _)

theorem joint_arithmetic_bounds : number_field_differential_condition_17 ∧ integral_model_hypothesis ∧ dedekind_extension_condition_68 :=
  ⟨differential_of_analytic_number_field exists_level_for_all_multiples.2 exists_level_for_all_multiples.1 dedekind_field_condition_holds_9
      analytic_number_field_condition_holds_2, number_field_of_level_bounds exists_level_for_all_multiples.2 dedekind_field_condition_holds_9,
    global_height_condition_holds_1 (number_field_of_analytic_bounds exists_level_for_all_multiples.1 dedekind_field_condition_holds_9
      analytic_number_field_condition_holds_2) number_field_polynomial_property_holds analytic_polynomial_theorem dedekind_specialization_hypothesis_holds
      matrix_field_property_1 polynomial_estimate_3⟩

end w_arith.NatBounds.NaturalBounds
