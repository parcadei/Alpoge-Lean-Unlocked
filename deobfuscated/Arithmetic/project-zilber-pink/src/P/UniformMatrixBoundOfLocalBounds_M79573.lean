module
public import P.ThetaPropertyOfDivisibleLevels_M91329
public import P.PairedMonomialIndex_M74252
public import P.PairedThetaEvaluation_M38560

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem uniform_matrix_bound_of_local_bounds (h_arg_3820 : genus_level_of_polynomial_family) (h_arg_11096 : positive_level_of_polynomial_dimension)
    (h_arg_8159 : uniform_dimension_of_bounded_and_level) (h_arg_2130 : genus_polynomial_of_degree_condition)
    (h_arg_5550 : uniform_level_condition_1) (hcomp : ∀ g M : ℕ, uniform_polynomial_condition_8 g M)
    (hfin : ∀ g M : ℕ, bounded_polynomial_condition_1 g M) (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ g M : ℕ, level_monomial_series_expansion g M)
    (h_loc_20120 : polynomial_degree_condition_111) (h_loc_3002 : ∀ g M : ℕ, nat_pair_condition_1 g M)
    (exists_det_difference_representation : polynomial_family_hypothesis) (hmt : ∀ (g M : ℕ) (hM : 0 < M), positive_level_polynomial_condition g M hM)
    (hbt : ∀ g M : ℕ, polynomial_dimension_condition_5 g M) :
    (∀ g M : ℕ, genus_level_condition_1 g M) ∧
      ∀ (g M : ℕ) (hM : 0 < M), positive_level_condition_3 g M hM := by
  have hE : ∀ g M : ℕ, uniform_dimension_condition g M := fun g M => h_arg_8159 g M (hfin g M) (parabolic_lie_automorphism_exp_of_nilpotent_ad g M)
  have hU := h_arg_2130 h_loc_20120
  refine ⟨fun g M => h_arg_3820 g M (hcomp g M) (hfin g M) (hE g M) (hU g) (h_loc_3002 g M) exists_det_difference_representation,
    fun g M hM => h_arg_11096 g M hM (hcomp g M) (hfin g M) (hE g M) (hU g) (h_loc_3002 g M)
      (h_arg_5550 g M hM (hfin g M) (hmt g M hM)) (hbt g M)⟩

theorem arithmetic_bound_of_polynomial_conditions (residue_coordinate_projection : arithmetic_specialization_bound)
    (h₁ : number_field_coefficient_condition_3) (h₂ : number_field_degree_condition_4) (h₃ : projective_differential_polynomial_condition)
    (h₄ : finite_support_condition_1) (h₅ : projective_arithmetic_polynomial_condition) (h₆ : arithmetic_polynomial_system_condition_1)
    (h₇ : arithmetic_polynomial_bound_9) (hχ : mv_polynomial_degree_condition_4)
    (hU : projective_form_arithmetic_polynomial_bound) :
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ number_field_degree_bound_condition g M hM N₁ := by
  intro g
  obtain ⟨M₁, hM₁, hU'⟩ := hU g
  refine ⟨4 * M₁, by positivity, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, hN₁, hu⟩ := hU' M hM (Dvd.dvd.trans ⟨4, by ring⟩ hdvd)
  exact ⟨N₁, hN₁, residue_coordinate_projection h₁ h₂ h₃ h₄ h₅ h₆ h₇ hχ g M hM N₁ (Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd) hu⟩

theorem combine_polynomial_field_conditions (residue_coordinate_projection : theta_intermediate_field_descent_condition)
    (h_arg_12769 : continuous_polynomial_approximation_1)
    (hF : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → period_frame_monic_theta_relation g M)
    (h₁ : scaled_frame_eq_of_paired_theta_eval_eq) (h₂ : continuous_polynomial_family)
    (h₃ : exists_theta_separating_polynomial_data) (h₄ : rational_representation_of_continuous_root) (h₅ : power_denominator_representation)
    (h₆ : rank_relation_ideal_is_prime) (h₇ : theta_coordinate_nonvanishing_exists) (h₈ : matrix_function_bound_1)
    (h₉ : zero_locus_subset_closure_of_nonvanishing) (h₁₀ : mv_polynomial_degree_condition_4)
    (hdesc : ∀ g M : ℕ, genus_level_field_condition g M) : exists_bihomogeneous_derivation_rank_relation :=
  residue_coordinate_projection (h_arg_12769 hF h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀) hdesc

end w_arith.AbelianHeights_1
