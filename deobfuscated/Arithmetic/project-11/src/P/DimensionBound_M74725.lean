import P.DegreeGrowthBound_M10391

section

namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1

def size_bound_3 (S N : ℕ) : ℕ := (N + S + 4) ^ (2 * S + 2)

def auxiliary_dimension_bound_2 (n d t : ℕ) : ℕ := size_bound_3 (2 * (n - 1)) (polynomial_degree_bound_three_params n d t) + polynomial_complexity_bound_5 n d t + 4 * n

def dimension_bound (n d t : ℕ) : ℕ := 6 * auxiliary_dimension_bound_2 n d t + polynomial_degree_bound_three_params n d t + 8 * (d + 2)

def tower_degree_bound_1 (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  elimination_degree_bound (auxiliary_degree_bound (B (dimension_bound n d t)) (B (dimension_bound n d t)) (dimension_bound n d t)) d

def admissible_growth_condition (k : ℕ → ℕ → ℕ → ℕ) (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, degree_growth_condition_2 n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      auxiliary_exponent_condition n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

end ExplicitBounds_1.PolynomialGrowthBounds
