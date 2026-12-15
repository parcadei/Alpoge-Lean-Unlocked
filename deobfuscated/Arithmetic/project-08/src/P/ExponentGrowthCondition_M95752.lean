module
public import P.IntegralProjectiveFamily_M18859
public import P.HasUniqueValuationExtension_M15773
public import P.NumberRingIdealFactorizationCondition_M07829

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open NumberField Height Module

def exponent_growth_condition : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], RegularFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g → ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IntegralProjectiveFamily F K n t y c

def uniform_extension_condition_1 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K)
  (c : Fin (n + 1) × Fin (n + 1) → F), IntegralProjectiveFamily F K n t y c → finrank (IntermediateField.adjoin F {t}) K ≤ n

def degree_set_condition_1 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n n' : ℕ) (h : ℝ),
  n ≤ n' → extension_height_condition F K n h → extension_height_condition F K n' h

def admissible_degree_set_3 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    RegularFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IntegralProjectiveFamily F K n t y c →
      {O ∈ stable_lift_count_estimate F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        logHeight₁ a ≤ A * (logHeight c + d + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def bounded_degree_set (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    RegularFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IntegralProjectiveFamily F K n t y c →
      ∀ J : ℝ, logHeight c ≤ J →
        (N : ℕ∞) < {O ∈ stable_lift_count_estimate F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          logHeight₁ a ≤ A * J}.encard →
        extension_height_condition F K n₀ (η * J + C * (1 + Real.log |(discr F : ℝ)|))

def place_count_over_values_bound : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], RegularFunctionField F K →
  ∀ (t : K) (n : ℕ), Transcendental F t → finrank (IntermediateField.adjoin F {t}) K ≤ n → ∀ Z : Set F,
    {O ∈ stable_lift_count_estimate F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤ n * Z.encard

def number_field_adjoin_of_valuation : Prop := valuation_field_condition_22 → place_count_over_values_bound

def dedekind_weight_of_arithmetic_subgroup : Prop := exponent_growth_condition → uniform_extension_condition_1 → degree_set_condition_1 → place_count_over_values_bound → w_arith.uniform_boundedness_of_preperiodic_points.dedekind_field_condition →
  (∀ d : ℕ, admissible_degree_set_3 {d}) → (∀ d : ℕ, bounded_degree_set {d}) → dedekind_weight_condition_2

def intermediate_field_height_condition_6 : Prop := exponent_growth_condition → degree_set_condition_1 → admissible_degree_set_3 Set.univ → bounded_degree_set Set.univ → effective_growth_condition

end w_arith.tower_pairing_criterion
