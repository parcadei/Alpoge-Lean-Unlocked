import P.AuxiliaryPolynomialRelations_M69152

section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.translated_modular_norm

def marked_ideal_order (q t : ℕ) : ℕ := 6 * q * (t + 1)
def six_mul_shifted_parameter_product (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def combined_polynomial_complexity_bound (s m κ d q t : ℕ) : ℕ := theta_table_size d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ

def seven_index_weight (q r : ℕ) (h o A J : ℝ) (w : SevenIndexConstraint r → ℝ) (x : SevenIndexConstraint r) : ℝ :=
  if x = SevenIndexConstraint.auxiliary_variable_polynomial_transform ∨ x = SevenIndexConstraint.exists_common_polynomial_denominator then (h + o) / J
  else if x = SevenIndexConstraint.beta then (q * h - A + o) / (r * J)
  else if x = SevenIndexConstraint.exists_quartic_duplication_matrix then (A + o) / J else w x

def binary_monomial_value (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * arithmetic_growth_bound q m + 9 * d * q) * h

def initial_weight_margin_bound : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : SevenIndexConstraint (marked_ideal_order q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤
        (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ
        (seven_index_weight q (marked_ideal_order q t) h o A (binary_monomial_value d q m h) w) 0 ∧
    recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ
        (seven_index_weight q (marked_ideal_order q t) h o A (binary_monomial_value d q m h) w) 0 +
        1 / (combined_polynomial_complexity_bound s m κ d q t : ℝ) ≤
      number_field_size_bound_1 s (six_mul_shifted_parameter_product s q t) m *
        (d * (arithmetic_growth_bound q m * (h - o) + (1 - 2 / (marked_ideal_order q t : ℝ)) * A - N - o) / binary_monomial_value d q m h)

def geometric_stage_weight_margin_bound : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : SevenIndexConstraint (marked_ideal_order q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
      8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ
          (seven_index_weight q (marked_ideal_order q t) h o A (binary_monomial_value d q m h) w) j ∧
      recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ
          (seven_index_weight q (marked_ideal_order q t) h o A (binary_monomial_value d q m h) w) j +
          1 / (combined_polynomial_complexity_bound s m κ d q t : ℝ) ≤
        geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ j * (d * (h - o) / binary_monomial_value d q m h)

def has_algebraic_point : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ j ≤ combined_polynomial_complexity_bound s m κ d q t) ∧
    Fintype.card (SevenIndexConstraint (marked_ideal_order q t)) ≤ combined_polynomial_complexity_bound s m κ d q t ∧ 5 ≤ combined_polynomial_complexity_bound s m κ d q t ∧ d + 1 ≤
        combined_polynomial_complexity_bound s m κ d q t ∧
    m + 1 ≤ combined_polynomial_complexity_bound s m κ d q t ∧ q + (marked_ideal_order q t) ^ 4 + arithmetic_growth_bound q m + 1 ≤ combined_polynomial_complexity_bound s m κ d q t ∧
    2 ≤ marked_ideal_order q t ∧ 5 * s + 2 ≤ six_mul_shifted_parameter_product s q t ∧
    10 * d * (2 * arithmetic_growth_bound q m + 9 * d * q) ≤ combined_polynomial_complexity_bound s m κ d q t

end w_arith.ridout_form_condition
