module
public import P.Height_M96889

@[expose] public section

noncomputable section

namespace w_arith.PolynomialConjugates

open Polynomial Real

def polynomial_matrix_property : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p ≠ 0 → is_root_family p α →
    (p.discr : K) = (p.leadingCoeff : K) ^ (2 * n - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def polynomial_rank_condition_8 : Prop :=
  ∀ (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (p : ℤ[X]), p.natDegree ≤ n →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ transformed_binary_form γ n p = q.homogenize n

def polynomial_minor_condition_1 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (γ : Matrix (Fin 2) (Fin 2) ℤ) (q : ℤ[X]),
    p ≠ 0 → is_root_family p α → q.natDegree ≤ n → transformed_binary_form γ n p = q.homogenize n →
      (height_1 q : ℝ) ≤ |(p.leadingCoeff : ℝ)| *
        ∏ i, (‖(γ 0 0 : ℂ) - α i * γ 1 0‖ + ‖(γ 0 1 : ℂ) - α i * γ 1 1‖)

def polynomial_determinant_condition : Prop :=
  ∀ A B C : ℝ, 0 < A → 0 < 4 * A * C - B ^ 2 →
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ.det = 1 ∧
      A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2 ≤
        A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2 ∧
      (A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2) *
          (A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2) ≤
        4 / 3 * (A * C - B ^ 2 / 4)

def polynomial_kernel_condition : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ),
    ternary_quadratic_eval α c x y = (∑ i, c i) * x ^ 2 + (-2 * ∑ i, c i * (α i).re) * x * y +
      (∑ i, c i * ‖α i‖ ^ 2) * y ^ 2

def matrix_evaluation_condition : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 2 ≤ n → Function.Injective α → (∀ i, 0 < c i) →
    0 < weighted_complex_quantity α c

def polynomial_matrix_degree_condition : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℤ),
    2 ≤ n → p.natDegree = n → p.discr ≠ 0 → is_root_family p α → (∀ i, 0 < c i) → IsUnit γ.det →
      ternary_quadratic_eval α c (γ 0 0) (γ 1 0) ≤ ternary_quadratic_eval α c (γ 0 1) (γ 1 1) →
        1 ≤ (p.leadingCoeff : ℝ) ^ 2 * (∏ i, (c i)⁻¹) * ternary_quadratic_eval α c (γ 0 0) (γ 1 0) ^ (n - 1) *
          ternary_quadratic_eval α c (γ 0 1) (γ 1 1)

def polynomial_matrix_size_condition : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (u₀ u₁ w₀ w₁ : ℝ), 1 ≤ n → (∀ i, 0 < c i) →
    ∏ i, (c i * (‖(u₀ : ℂ) - α i * u₁‖ + ‖(w₀ : ℂ) - α i * w₁‖) ^ 2) ≤
      (2 * (ternary_quadratic_eval α c u₀ u₁ + ternary_quadratic_eval α c w₀ w₁) / n) ^ n

def polynomial_matrix_condition_20 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    is_root_family p α → (∀ i, 0 < c i) →
      ∃ q : ℤ[X], q.natDegree ≤ n ∧ polynomial_pair_degree_condition n p q ∧
        (height_1 q : ℝ) ≤ 3 ^ n * (|(p.discr : ℝ)| * weighted_complex_size α c) ^ (1 / ((n : ℝ) - 2))

def matrix_polynomial_bound_condition : Prop :=
  polynomial_matrix_property → polynomial_rank_condition_8 → polynomial_minor_condition_1 → polynomial_determinant_condition → polynomial_kernel_condition →
    matrix_evaluation_condition → polynomial_matrix_degree_condition → polynomial_matrix_size_condition → polynomial_matrix_condition_20

end w_arith.PolynomialConjugates
