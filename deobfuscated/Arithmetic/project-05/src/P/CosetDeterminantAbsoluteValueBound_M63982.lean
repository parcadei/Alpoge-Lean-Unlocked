import P.ReflectedPolynomialDerivationBound_M68923

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial Module Height AmpleCotangent_1.PolynomialHeights

def coset_determinant_absolute_value_bound : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (v : AbsoluteValue F ℝ) (n : ℕ) (Λ : Set τ)
    (ρ : ι → MvPolynomial τ F) (s : CosetPolynomialFamily F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b₀ : τ) (a N₀ : ℕ)
    (complexity_select_option : polynomial_bound_data_1 q (N₀ + a * s.m) → (Fin a → Fin s.N) × (Fin N₀ → τ × τ)), 0 < q → Fintype.card τ ≤ n →
    s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.HomogeneousGluingLaw ρ z → (∀ j, HomogeneousOppositeMap ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b₀ ≠ 0 →
    let Δ := (monomial_coeff_matrix fun k => selected_polynomial_product (reflected_polynomial_derivation_bound s z y b₀) (coordinate_minor_polynomial_1 z y) (complexity_select_option k).1 (complexity_select_option k).2).det
    let R := Fintype.card (polynomial_bound_data_1 q (N₀ + a * s.m))
    let N := N₀ + a * s.m
    let S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
    let M := ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (jacobian_minor Λ z (Fin.cons z y) p.1 p.2)
    let Z := ⨆ l, v (z l)
    v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) *
          v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R) ∧
      (IsNonarchimedean v → v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R))

def absolute_value_hypothesis_8 : Prop :=
  ∀ (F ι τ : Type) [Field F] [NumberField F] [Fintype τ] (n : ℕ) (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : CosetPolynomialFamily F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), 0 < q → Fintype.card τ ≤ n → s.m ≤ n →
    s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.HomogeneousGluingLaw ρ z → (∀ j, HomogeneousOppositeMap ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    ∃ N₀ : ℕ, ∀ a : ℕ, 0 < a →
      ((q + 1 : ℝ) + q * ((a * s.k : ℝ) - 2 * N₀) / (N₀ + a * s.m)) * logHeight z ≤ number_field_family_height_1 Λ z y +
        q * a / (N₀ + a * s.m) * (coeffHeight_1 s.σ + finrank ℚ F * Real.log ((2 * n + 1) ^ (2 * n) * q ^ s.m)) +
        q * N₀ / (N₀ + a * s.m) * (finrank ℚ F * Real.log (2 * q))

def number_field_absolute_value_condition_82 : Prop :=
  homogeneous_span_condition_1 → number_field_absolute_value_condition_26 → common_zero_eq_origin → linear_forms_span_variables_of_independent → homogeneous_span_by_selected_products → number_field_absolute_value_condition_20 → coset_determinant_absolute_value_bound →
    number_field_polynomial_bound_10 → absolute_value_hypothesis_8

def tangent_height_inequality : Prop := log_height_le_empty_tangent_height → absolute_value_hypothesis_8 → directional_derivative_nonneg_criterion → number_field_absolute_value_comparison_3 → witt_homogeneous_certificate.polynomial_height_condition_1

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
