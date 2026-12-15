module
public import P.DedekindArithmeticOfHeightBound_M15766
public import P.PeriodNeighborhood_M54826

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def projection_condition : Prop := local_height_contribution_lower_bounds → dedekind_field_hypothesis_6

def convex_family_condition : Prop := local_height_contribution_lower_bounds → eventually_nonneg_local_height_condition

def core_hypothesis_16 : Prop :=
  dedekind_specialization_hypothesis →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → positive_level_condition_1 g M hM) →
    matrix_function_bound_1 → analytic_number_field_transfer_condition → arithmetic_analytic_condition → archimedean_analytic_condition → evaluation_comparison_ae_nonzero_constant

theorem analytic_arithmetic_reduction (h_loc_25007 : exists_ne_zero_theta_value) (h₃ : lang_silverman_height_condition)
    (h₄ : canonical_height_condition_1) (h₆ : lang_silverman_lower_bound) (h₇ : abelian_height_hypothesis)
    (h₈ : ∀ g, @lang_silverman_of_height_condition g) (h₉ : ∀ g, @arithmetic_height_hypothesis_1 g) (hAn : matrix_function_bound_1)
    (h_loc_622 : analytic_number_field_condition_2) (h_loc_392 : arithmetic_analytic_condition) (h_arg_4890 : theta_values_up_to_scalar)
    (h_loc_10636 : algebraic_linear_relation_condition) (h_loc_20694 : analytic_number_field_condition_3) (h_loc_14094 : evaluation_comparison_ae_nonzero_constant)
    (h_arg_12313 : analytic_height_condition_1) (h_arg_13444 : analytic_embedding_condition) (h_arg_11140 : analytic_growth_hypothesis_3)
    (h_arg_6064 : arithmetic_function_condition) (h_exists_166 : arithmetic_analytic_hypothesis_of_criterion)
    (h_loc_8282 : analytic_family_bound) (h_arg_14177 : arithmetic_analytic_bound_2)
    (h_loc_10724 : local_height_contribution_lower_bounds) (h_arg_4967 : convex_family_condition)
    (h_arg_648 : projection_condition) (h₁₁ : ∀ g, @finite_support_local_height_contribution g) (hH : real_constant_of_finite_local_height_support) :
    regular_evaluation_model_constant_is_real :=
  dedekind_condition_of_local_bounds_1 h_loc_25007 h₃ h₄ h₆ h₇ h₈ h₉ hAn h_loc_622 h_loc_392 h_arg_4890 h_loc_10636 h_loc_20694 h_loc_14094 h_arg_12313
    h_arg_13444 h_arg_11140 h_arg_6064 h_exists_166 h_loc_8282 h_arg_14177 (h_arg_4967 h_loc_10724) h₁₁ (h_arg_648 h_loc_10724) hH

end w_arith.AbelianHeights_1
