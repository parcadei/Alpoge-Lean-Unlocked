module
public import P.MatrixSplittingConditions_M06465

@[expose] public section

namespace w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1

open NumberField Height Real Module Polynomial w_arith.quadratic_field_conjugate_height_bound

def arithmetic_bound_condition_6 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s d : ℕ, dedekind_parameter_condition_1 N s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (curve_points N f).encard ≤ B N s d

def arithmetic_scale_condition (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e : ℕ, Hyperbolic_1 N (k + 2) → bounded_arithmetic_data N k e (S N k e)

def polynomial_parameter_bound (N k e K B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, field_tuple_condition ρ →
    ∀ (x₀ : L) (Y : Finset L), specialized_monomial_linear_map ρ x₀ ≠ 0 →
      (∀ x ∈ Y, specialized_monomial_linear_map ρ x ≠ 0 ∧ (∃ z : L, z ^ N * specialized_monomial_linear_map ρ x₀ = specialized_monomial_linear_map ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ K * (logHeight₁ x + projective_tuple_height ρ + e)) →
      Y.card ≤ B

def uniform_number_field_polynomial_bound (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e K : ℕ, Hyperbolic_1 N (k + 2) → polynomial_parameter_bound N k e K (U N k e K)

def arithmetic_scale_bound (S : ℕ → ℕ → ℕ → ℕ) (N s d : ℕ) : ℕ :=
  N * ∑ e ∈ Finset.range (d * s.factorial + 1), (S N (s - 2) e + S N (s - 3) e) + s

def sum_of_scaled_parameter_values (U : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (N k e : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (e + 1), U N k m (C m * (2 * k + 6))

end w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1
