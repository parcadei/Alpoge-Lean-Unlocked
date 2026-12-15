module
public import P.PolynomialParameterBound_M73417
public import P.ExceptionalPrimeWeightBoundOfPowerRati_M52396

@[expose] public section

namespace w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1

def dedekind_degree_factor (k : ℕ) : ℕ := 2 * (k + 2) ^ 2 * (6 * k + 7) + 2 * (k + 2) * (3 * k + 5)

def dedekind_level_bound (N k : ℕ) : ℕ := N * (k + 2).choose 2

def dedekind_degree_factor_1 (N k : ℕ) : ℕ := 3 * (3 * k + 4) * dedekind_level_bound N k

def ideal_size_bound (N k K : ℕ) : ℕ := 3 * dedekind_level_bound N k * (dedekind_degree_factor k + K * (3 * k + 4))

def dedekind_complexity_bound (N k e K C : ℕ) : ℕ :=
  3 * dedekind_level_bound N k * (dedekind_degree_factor k * e + 2 * (ideal_size_bound N k K + 1) * e + K * ((3 * k + 4) * e + e) + C) + e

noncomputable section

open NumberField Height IsDedekindDomain Real Module w_arith.quadratic_field_conjugate_height_bound

def dedekind_local_condition_23 : Prop :=
  ∀ (k : ℕ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), field_tuple_condition ρ →
    specialized_monomial_linear_map ρ x ≠ 0 → specialized_monomial_linear_map ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      prime_power_weight_bound (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀) ≤ dedekind_degree_factor k * (tuple_local_size ρ x + finrank ℚ L)

def dedekind_uniform_bound_condition : Prop :=
  ∀ N k e K C : ℕ, Hyperbolic_1 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e →
    ∀ ρ : Fin (k + 1) → L, field_tuple_condition ρ → ∀ (x₀ : L) (x : Fin (ideal_size_bound N k K + 1) → L), specialized_monomial_linear_map ρ x₀ ≠ 0 →
      (∀ i, specialized_monomial_linear_map ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * specialized_monomial_linear_map ρ x₀ = specialized_monomial_linear_map ρ (x i)) ∧
        logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
        log |(discr L : ℝ)| ≤ K * (logHeight₁ (x i) + projective_tuple_height ρ + e)) →
      ∑ i, tuple_local_size ρ (x i) ≤ prime_power_weight_bound (coordinate_prime_support ρ ∪ ⋃ i, exceptional_prime_set_1 ρ (x i)) +
          1 / ((dedekind_degree_factor_1 N k : ℝ) + 1) * (∑ i, logHeight₁ (x i) + projective_tuple_height ρ) + log |(discr L : ℝ)| + C →
        logHeight₁ (x 0) ≤ dedekind_complexity_bound N k e K C

def dedekind_field_hypothesis_5 : Prop := dedekind_local_condition_23 → dedekind_uniform_bound_condition

end

end w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1
