module
public import P.ArithmeticPolynomialOfPlaceConditions_M04527
public import P.AnalyticMatrixBoundTransfer_M01925

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain

def dedekind_field_hypothesis_6 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∀ w, m.local_height_contribution w ≠ ⊥

def regular_evaluation_model_constant_is_real : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∃ h : ℝ, m.lang_silverman_constant = (h : EReal)

def real_constant_of_finite_local_height_support : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g),
    m.Regular_1 → (∀ w, m.local_height_contribution w ≠ ⊥) →
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.local_height_contribution w ≤ (normalizedLogAbs_1 w w c : EReal)) →
    (Function.support m.local_height_contribution).Finite → ∃ h : ℝ, m.lang_silverman_constant = (h : EReal)

theorem dedekind_arithmetic_of_height_bound (hB : local_height_bound_and_finite_support) (h_arg_7791 : dedekind_field_hypothesis_6)
    (hH : real_constant_of_finite_local_height_support) : regular_evaluation_model_constant_is_real := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hB g
  obtain ⟨M₂, hM₂, hC⟩ := h_arg_7791 g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  obtain ⟨hc, hfin⟩ := hA M hM d₁ τ hτ L i y hy hζ hD F ρ hρ m hm
  exact hH g L _ m hm (hC M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm) hc hfin

theorem dedekind_condition_of_local_bounds_1 (h_loc_25007 : exists_ne_zero_theta_value) (h₃ : lang_silverman_height_condition)
    (h₄ : canonical_height_condition_1) (h₆ : lang_silverman_lower_bound) (h₇ : abelian_height_hypothesis)
    (h₈ : ∀ g, @lang_silverman_of_height_condition g) (h₉ : ∀ g, @arithmetic_height_hypothesis_1 g) (hAn : matrix_function_bound_1)
    (h_loc_622 : analytic_number_field_condition_2) (h_loc_392 : arithmetic_analytic_condition) (h_arg_4890 : theta_values_up_to_scalar)
    (h_loc_10636 : algebraic_linear_relation_condition) (h_loc_20694 : analytic_number_field_condition_3) (h_loc_14094 : evaluation_comparison_ae_nonzero_constant)
    (h_arg_12313 : analytic_height_condition_1) (h_arg_13444 : analytic_embedding_condition) (h_arg_11140 : analytic_growth_hypothesis_3)
    (h_arg_6064 : arithmetic_function_condition) (h_exists_166 : arithmetic_analytic_hypothesis_of_criterion)
    (h_loc_8282 : analytic_family_bound) (h_arg_14177 : arithmetic_analytic_bound_2)
    (h_le_2504 : eventually_nonneg_local_height_condition) (h₁₁ : ∀ g, @finite_support_local_height_contribution g)
    (h_arg_7791 : dedekind_field_hypothesis_6) (hH : real_constant_of_finite_local_height_support) : regular_evaluation_model_constant_is_real :=
  dedekind_arithmetic_of_height_bound
    (lang_silverman_of_arithmetic_bounds
      (arithmetic_polynomial_of_place_conditions h_loc_25007 h₃ h₄
        (analytic_matrix_bound_transfer h_loc_25007 hAn h_loc_622 h_loc_392 h_arg_4890 h_loc_10636 h_loc_20694 h_loc_14094 h_arg_12313 h_arg_13444
          h_arg_11140 h_arg_6064 h_exists_166 h_loc_8282 h_arg_14177) h₆ h₇ h₈ h₉)
      h_le_2504 h₁₁)
    h_arg_7791 hH

end w_arith.AbelianHeights_1
