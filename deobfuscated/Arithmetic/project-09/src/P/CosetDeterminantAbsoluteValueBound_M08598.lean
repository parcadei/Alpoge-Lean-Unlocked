module
public import P.LinearSystemSolutionQuotSizeBound_M48323
public import P.UniformDimensionBound_M58228

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1.PolynomialHeights

open MvPolynomial

def absolute_value_polynomial_condition : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j, Tangent_1 ρ z (y j)) →
    ∀ j, Tangent_1 ρ z (∑ k, G j k • y k + c j • z)

def absolute_value_polynomial_condition_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (g : MvPolynomial (Fin (r + 1)) F) (s : CosetPolynomialFamily ρ), s.coset_polynomial_condition g → ∀ n : ℕ, 0 < n →
    ∃ (N₀ D : ℕ) (τ : Fin D → Fin n → ℤ), 0 < D ∧ bounded_exponent_condition F τ (N₀ + (2 * N₀ + 1) * s.m) ∧
      ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, Tangent_1 ρ z (y j)) →
        eval z g ≠ 0 → z b ≠ 0 → augmented_minor z y ≠ 0 →
        ∃ complexity_select_option : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1)),
          (polynomial_evaluation_matrix_1 τ fun k => selected_polynomial_product (coset_coordinate_polynomial s z y b) (coordinate_minor_polynomial_1 z y) (complexity_select_option k).1 (complexity_select_option k).2).det ≠ 0

def polynomial_absolute_value_condition : Prop :=
  multivariate_degree_condition_15 → sharp_mordell_count_condition_1 → multivariate_polynomial_condition_16 → coordinate_minor_linearity_and_span → homogeneous_span_by_selected_products → multivariate_degree_condition_20 → multivariate_height_condition_1 →
    absolute_value_polynomial_condition_2

def coset_determinant_absolute_value_bound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (s : CosetPolynomialFamily ρ) (n N₀ D : ℕ) (τ : Fin D → Fin n → ℤ),
    bounded_exponent_condition F τ (N₀ + (2 * N₀ + 1) * s.m) → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ) (z : Fin (r + 1) → F)
    (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (complexity_select_option : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, Tangent_1 ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → augmented_minor z y ≠ 0 →
      v (polynomial_evaluation_matrix_1 τ fun k => selected_polynomial_product (coset_coordinate_polynomial s z y b₀) (coordinate_minor_polynomial_1 z y) (complexity_select_option k).1 (complexity_select_option k).2).det ^ n *
          v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
        (Λ * coset_polynomial_size s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
          (⨆ I, v (augmented_minor z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) ∧
      (IsNonarchimedean v →
        v (polynomial_evaluation_matrix_1 τ fun k => selected_polynomial_product (coset_coordinate_polynomial s z y b₀) (coordinate_minor_polynomial_1 z y) (complexity_select_option k).1 (complexity_select_option k).2).det ^ n *
            v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
          (coset_polynomial_size s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
            (⨆ I, v (augmented_minor z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D))

def absolute_value_polynomial_estimate_3 : Prop :=
  linear_system_solution_quot_size_bound → absolute_value_polynomial_condition → multivariate_coefficient_condition_1 → multivariate_polynomial_condition_16 → coordinate_minor_linearity_and_span → multivariate_specialization_condition_1 → effective_coset_bound_1 →
    local_height_control → coset_determinant_absolute_value_bound

def faltings_coset_bound_3 : Prop :=
  absolute_value_polynomial_condition_2 → coset_determinant_absolute_value_bound → evaluation_log_height_sum → absolute_value_field_condition_3 → uniform_dimension_bound_2

end w_arith.AmpleCotangent_1.PolynomialHeights
