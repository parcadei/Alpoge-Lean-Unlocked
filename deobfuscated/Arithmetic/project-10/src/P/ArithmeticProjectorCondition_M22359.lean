module
public import P.SzpiroIndex_M26041
public import P.SharpInequalityAt_M24050

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

def number_field_height_hypothesis : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → szpiro_constant_condition (initial_growth_bound K)

def number_field_degree_hypothesis : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → unary_szpiro_bound (sequence_threshold K)

def arithmetic_projector_condition : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → unary_growth_condition (szpiro_bound_of_unary_function K)

def szpiro_constant_of_natural_inequality : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → szpiro_constant_bound (szpiro_bound_of_unary_function K)

def szpiro_bound_of_natural_inequality : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) →
    szpiro_bound_condition_1 (szpiro_index_threshold K)

def number_field_integrality_hypothesis : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → szpiro_uniform_bound (szpiro_recursive_growth_bound K)

def szpiro_bound_of_natural_inequalities : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → szpiro_index_bound_condition (iterated_parameter_bound K)

def uniform_szpiro_of_natural_inequality : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) →
    uniform_szpiro_condition (final_growth_bound K)

def unary_szpiro_bounds_computability : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (initial_growth_bound K) ∧ Computable (sequence_threshold K) ∧ Computable (szpiro_bound_of_unary_function K) ∧
      Computable (szpiro_index_threshold K) ∧ Computable (szpiro_recursive_growth_bound K) ∧
      Computable (iterated_parameter_bound K) ∧ Computable (final_growth_bound K)

def szpiro_parameter_bounds_of_etale_solution : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, EtaleSolution d (1 / ((t : ℝ) + 1)) (A d t)) →
    szpiro_parameter_bound (szpiro_bound_of_binary_function A) ∧ szpiro_uniform_parameter_bound (szpiro_bound_of_binary_function A)

def sharp_szpiro_and_j_height_of_sharp_inequality : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, SharpInequalityAt_1 d (1 / ((t : ℝ) + 1)) (C d t)) →
    SzpiroFieldSharpWith_1 (szpiroFieldSharpConst_1 C) ∧ JInvariantHeightFieldSharpWith_1 (szpiroFieldSharpConst_1 C)

def szpiro_exponent_bounds_of_etale_solution : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, EtaleSolution d (1 / ((t : ℝ) + 1)) (A d t)) →
    szpiro_exponent_bound (szpiro_bound_of_binary_function A) ∧ szpiro_two_parameter_bound (szpiro_auxiliary_bound A)

def generalized_szpiro_of_sharp_inequality : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, SharpInequalityAt_1 d (1 / ((t : ℝ) + 1)) (C d t)) →
    GeneralisedSzpiroFieldSharpWith_1 (szpiroFieldSharpConst_1 C) ∧
      binary_szpiro_constant_bound (szpiro_degree_bound_at_index C)

def bad_place_j_height_of_abc_bounds : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, EtaleSolution d (1 / ((t : ℝ) + 1)) (A d t)) →
    szpiro_growth_condition (szpiro_degree_bound A)

def binary_szpiro_bounds_computability : Prop :=
  ∀ A : ℕ → ℕ → ℕ, Computable₂ A →
    Computable₂ (szpiro_bound_of_binary_function A) ∧ Computable₂ (szpiroFieldSharpConst_1 A) ∧
      Computable₂ (szpiro_auxiliary_bound A) ∧ Computable₂ (szpiro_degree_bound_at_index A) ∧
      Computable (szpiro_degree_bound A)

def discriminant_bound_condition_1 : Prop := szpiro_pairing_condition → cube_square_gap_bound_of_abc → number_field_height_hypothesis

def dedekind_weight_condition : Prop := szpiro_pairing_condition → uniform_error_of_szpiro_bound → number_field_degree_hypothesis

def arithmetic_projector_of_szpiro_conditions : Prop :=
  szpiro_pairing_condition → uniform_error_of_szpiro_bound → finite_place_order_hypothesis → szpiro_bound_of_conjecture_and_uniform_error → arithmetic_projector_condition

def dedekind_and_ideal_conditions_of_projector : Prop := arithmetic_projector_condition → szpiro_constant_of_natural_inequality ∧ szpiro_bound_of_natural_inequality

def different_norm_condition : Prop := faltings_height_bound_of_natural_inequality → number_field_integrality_hypothesis

def period_lower_bound_of_abc_reduction : Prop :=
  two_cubic_hypothesis → sharp_szpiro_conjecture →
    (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt_1 ε K → szpiro_bound_with_loss_and_constant ε K) → szpiro_bound_of_natural_inequalities

def dedekind_number_field_condition_17 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → (n.divisors.card : ℝ) ≤ ((2 * k) ^ 2 ^ k : ℕ) * (n : ℝ) ^ (1 / (k : ℝ))

def discriminant_divisor_bound_reduction : Prop :=
  dedekind_number_field_condition_17 → arithmetic_projector_condition → uniform_szpiro_of_natural_inequality

def arithmetic_extension_of_szpiro_bounds : Prop :=
  szpiro_height_bound_of_etale_solution → local_conductor_szpiro_inequality → szpiro_height_bound → szpiro_discriminant_bound_1 → szpiro_parameter_bounds_of_etale_solution

def normalized_szpiro_and_j_height_reduction : Prop :=
  degree_error_bound_of_szpiro_estimates → local_conductor_szpiro_inequality → szpiro_height_bound → szpiro_discriminant_bound_1 → sharp_szpiro_and_j_height_of_sharp_inequality

def szpiro_and_height_with_discriminant_error : Prop := sharp_szpiro_condition → sharp_szpiro_conjecture_for_two_cubics → szpiro_exponent_bounds_of_etale_solution

def szpiro_and_height_with_normalized_discr : Prop :=
  sharp_szpiro_condition → sharp_szpiro_conjecture_for_two_cubics → generalized_szpiro_of_sharp_inequality

def bad_place_j_height_of_conductor_bound : Prop :=
  ∀ A : ℕ → ℕ → ℕ, szpiro_uniform_parameter_bound (szpiro_bound_of_binary_function A) → szpiro_growth_condition (szpiro_degree_bound A)

def szpiro_consequences_of_parameter_bounds : Prop :=
  (∀ C : ℕ → ℕ, unary_growth_condition C → szpiro_growth_property) ∧ (∀ C : ℕ → ℕ, szpiro_constant_bound C → szpiro_discriminant_conjecture) ∧
    (∀ C : ℕ → ℕ, szpiro_uniform_bound C → two_cubic_sharp_szpiro_conjecture) ∧
    (∀ A : ℕ → ℕ → ℕ, szpiro_parameter_bound A → szpiro_inequality_condition) ∧
    (∀ A : ℕ → ℕ → ℕ, szpiro_two_parameter_bound A → szpiro_ratio_log_tame_conductor_bound)

end Corollaries_1
