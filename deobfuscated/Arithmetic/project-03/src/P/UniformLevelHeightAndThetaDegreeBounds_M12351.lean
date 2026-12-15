import P.NormLeTwiceError_M60881
import P.ArithmeticGrowthMono_M71496
import P.ModelLiftingPrinciples_M81673

namespace w_arith.NatBounds.ArithmeticEstimates
open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.RealPolynomialCoordinates w_arith.V.EffectiveForm_1 w_arith.NatBounds.CommonModulusApproximation_1 w_arith.NatBounds.FiniteEnumeration_12 NumberFieldEmbeddings_1
open scoped Nat

theorem bound_index : WittHomogeneityHypotheses := by
  have h_loc_2886 := analytic_number_field_property matrix_function_bound_holds analytic_finiteness_principle
  have h_loc_392 : arithmetic_analytic_condition := arithmetic_analytic_spec CoordinateMap.linear_independence_condition_holds
  have hU := intermediate_field_valuation_condition_holds_7 valuation_extension_property_holds_4
  have hT := valuation_tower_compatibility_1 hU
  exact ⟨number_field_integrality_condition_holds_3, height_one_place_bound_3, number_field_algebra_property,
    intermediate_valuation_condition_holds_5
      (valuation_extension_condition_holds_20 (valuation_extension_condition_verified intermediate_valuation_extension))
      (valuation_transfer_condition_holds (valuation_condition_of_extension valuation_intermediate_field_theorem hT))
      (intermediate_valuation_estimate_2 (valuation_extension_condition_valid hU) (valuation_derivation_condition_holds
        (valuation_center_property hU valuation_intermediate_field_theorem hT)))
      (valuation_extension_relation (valuation_independence_of_intermediate_valuation valuation_subring_extension hU)),
    dedekind_valuation_estimate (lang_silverman_height_reduction continuous_matrix_spec),
    analytic_matrix_bound_transfer continuous_matrix_spec matrix_function_bound_holds analytic_finiteness_principle h_loc_392
      analytic_number_field_condition_holds_2
      (analytic_number_field_of_measure_conditions CoordinateMap.linear_independence_condition_holds number_field_measure_condition_holds arithmetic_measure_bound)
      analytic_number_field_condition_holds_1 (continuous_extension_criterion dedekind_specialization_hypothesis_holds
        (fun _ => ⟨2, two_pos, fun _ hM hd => arithmetic_bound_of_even hM (even_iff_two_dvd.mpr hd)⟩)
        matrix_function_bound_holds h_loc_2886 h_loc_392 (number_field_analytic_estimate matrix_function_bound_holds h_loc_2886))
      analytic_number_field_property number_field_analytic_estimate number_field_measure_estimate analytic_measure_bound_3
      analytic_field_extension_estimate analytic_family_bound_holds finite_group_analytic_estimate,
    number_field_height_one_bound, dedekind_coordinate_spec, number_field_intermediate_field_estimate, number_field_base_change_1,
    real_coordinate_dedekind_criterion, number_field_intermediate_field_bound_1⟩

noncomputable def combined_dimension_genus_growth_bound : ℕ → ℕ :=
  combined_growth_bound_2 core_dimension_bound core_dimension_bound_1 complex_matrix_dimension (fun _ => 4) (fun _ => 12) genus_bound_3

theorem uniform_level_height_and_theta_degree_bounds : dedekind_estimate_1 combined_dimension_genus_growth_bound core_height_bound ran_100 dimension_constant :=
  product_coordinate_bound (uniform_parameter_reduction computable_uniform_bounds.1.1 computable_uniform_bounds.1.2.1
    (B := complex_matrix_dimension) complex_matrix_result coordinate_condition_four
    (matrix_group_condition_twelve exists_period_shift_of_theta_data_equivalent CoordinateMap.differentiability_holds) computable_uniform_bounds.1.2.2)
    factorial_embedding_bound polynomial_dimension_bound_pos fun _ _ hM hd => polynomial_bound_of_dimension_dvd hM hd

def dimension_level_bound (g M : ℕ) : ℕ := core_height_bound g M * (ran_100 g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g

theorem log_factorial_height_bound (g M : ℕ) : Real.log (core_height_bound g M * (ran_100 g M)! ^ (6 * g) : ℕ) -
    Real.log ((2 * Real.pi) ^ g * √(dimension_constant g M)) ≤ dimension_level_bound g M := by
  have hA : (1 : ℝ) ≤ (16 * (2 * (g + 1)!) ^ g : ℕ) := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by positivity))
  have hb : dimension_constant g M = ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ)⁻¹ := by
    rw [dimension_constant, one_div_pow]; push_cast; field_simp
  rw [dimension_level_bound, Nat.cast_add, hb]
  generalize ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ) = A at hA
  have h₁ := Real.log_nonneg (one_le_pow₀ (n := g) (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]))
  have h₂ := Real.log_le_self (zero_le_one.trans hA)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_inv]
  linarith [Real.log_le_self (Nat.cast_nonneg (core_height_bound g M * (ran_100 g M)! ^ (6 * g)))]

theorem period_presentation_of_graded_bounds (S : Neron_1.ModelLiftingPrinciples) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : GradedOperatorExpansion.uniform_matrix_bound M₁ C₁)
    {C : ℕ → ℕ → ℕ → ℕ}
    (le : ∀ g n d, combined_degree_bound_4 M₁ (fun g => combined_dimension_genus_growth_bound g * combined_dimension_genus_growth_bound g) C₁ dimension_level_bound g n d ≤ C g n d) :
    ComplexPeriodPresentation ∧ eventual_model_height_bound_spec C ∧ uniform_triple_bound C :=
  arithmetic_growth_of_auxiliary_bounds bound_index S hθ uniform_level_height_and_theta_degree_bounds (fun g M hM hd =>
    auxiliary_property_holds g M hM ((uniform_level_height_and_theta_degree_bounds g).2 M hM hd).2.2.2.2.1) log_factorial_height_bound le

theorem period_bounds_of_common_majorant {H : ℕ → ℕ} (h : Num_100 H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ) :
    combined_degree_bound_4 M₁ (fun g => L₁ g * L₂ g * L₃ g * (L₁ g * L₂ g * L₃ g)) (fun g n M d => C₁ (g + n + M + d))
      (fun g M => N g M * (δ g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g) g n d ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.apply_le_iterate_succ (h.lev_100 hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  unfold combined_degree_bound_4 auxiliary_number_field_degree_bound
  refine h.lev_100 (i := 199) (h.lev_100 (i := 198) ?_ (bound_of_disjoint_prime_supports h (n := 100) 97 ?_ fun _ _ => ?_)) ?_
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply two hM | apply two hN
    | apply two hδ | apply growth_of_pointwise_le h h₁ | apply growth_of_pointwise_le h h₂ | apply growth_of_pointwise_le h h₃ | apply growth_of_pointwise_le h hC
    | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le | beta_reduce

theorem complex_period_and_height_bounds (S : GradedOperatorExpansion.ModelLiftingPrinciples) (S' : Neron_1.ModelLiftingPrinciples) {M₃ : ℕ → ℕ → ℕ} (hA : GradedOperatorExpansion.theta_locus_degree_and_height_conditions M₃)
    (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) :
    ComplexPeriodPresentation ∧ (eventual_model_height_bound_spec fun g n d => ack 28 (g + n + d + 5)) ∧ uniform_triple_bound fun g n d => ack 28 (g + n + d + 5) := by
  have hN := arithmetic_spec
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (norm_le_twice_error (m := 25) (by omega) _)
  refine period_presentation_of_graded_bounds S' (ackermann_matrix_bound S hA) fun g n d => ?_
  rw [Nat.add_comm _ 5]
  exact (ackermann_iterate_absorption (m := 26) (by omega) (period_bounds_of_common_majorant (C₁ := fun t => ack 23 (t + 5)) (prime_power_window_ack (by omega))
    (fun g n => up (arithmetic_bound_le_ack hM g n) (by omega)) (fun g M => up ((computable_uniform_bounds.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (core_arithmetic_estimate g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) natural_growth_bound_2 tower_constants_comparison_with_ack
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (tower_constants_comparison_with_ack g) (by omega)) (fun t => up le_rfl (by omega)) g n d) (by omega)).trans
      (iterate_ack_le_succ 27 5 _)

end w_arith.NatBounds.ArithmeticEstimates
