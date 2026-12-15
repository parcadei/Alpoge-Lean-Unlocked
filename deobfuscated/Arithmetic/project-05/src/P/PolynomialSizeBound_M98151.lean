module
public import P.IdealHeightCondition_M49717
public import P.PolynomialBoundSpec_M16620

@[expose] public section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset

def coefficient_height_power_bound (d H : ℕ) : ℕ := ((2 * d + 1) * ((d + 1) * H)) ^ (2 * d + 1)

def polynomial_size_bound_7 (d H b : ℕ) : ℕ := coefficient_height_power_bound d H + 18 * (d + 1) * (b + 1)

def polynomial_size_bound_6 (H : ℕ) : ℕ := 2 * H + 3

def polynomial_size_cutoff_2 (a : ℕ) : ℕ := 4 * (a + 1)

def scaled_polynomial_size_cutoff (a b : ℕ) : ℕ := 12 * (polynomial_size_cutoff_2 a + 1) * (b + 1)

noncomputable def integer_polynomial_transform (f : ℤ[X]) (J l : ℕ) : ℤ[X] :=
  ∏ i ∈ range J, f.comp (X + C ((i * l : ℕ) : ℤ))

def polynomial_family_bound (d H J l : ℕ) : ℕ := ((d + 1) * H * (J * l + 1) ^ d) ^ J

def polynomial_family_iteration_bound (K : ℕ → ℕ → ℕ → ℕ) (d H J : ℕ) : ℕ :=
  polynomial_family_bound d H J (polynomial_size_bound_6 H) * 2 ^ (J * d) *
      K (J * d) (polynomial_family_bound d H J (polynomial_size_bound_6 H)) 0 +
    polynomial_family_bound d H J (polynomial_size_bound_6 H)

def polynomial_size_increment_budget (d H a b : ℕ) : ℕ :=
  12 * (b + 1) * (polynomial_size_cutoff_2 a * polynomial_size_bound_6 H + d * scaled_polynomial_size_cutoff a b) + polynomial_size_bound_7 d H b

def iterated_polynomial_family_bound (K : ℕ → ℕ → ℕ → ℕ) (d H a b : ℕ) : ℕ :=
  polynomial_size_increment_budget d H a b ^ (a + 1) + scaled_polynomial_size_cutoff a b * polynomial_size_bound_6 H +
    9 * polynomial_family_iteration_bound K d H (scaled_polynomial_size_cutoff a b) * polynomial_size_bound_7 d H b ^ (4 * a + 5) + 1

def polynomial_count_bound (K : ℕ → ℕ → ℕ → ℕ) (d H k a b : ℕ) : ℕ :=
  iterated_polynomial_family_bound K d H a b + (3 * (b + 1) * 4 ^ (k * polynomial_size_bound_7 d H b)) ^ (a + 1)

def polynomial_degree_height_bound (d H : ℕ) : ℕ := coefficient_height_power_bound d H + 2 * d + 2

noncomputable def polynomial_sieve_constant (d H k : ℕ) : ℝ := 1 / (2 * 4 ^ (k * polynomial_degree_height_bound d H))

def polynomial_family_size_bound_1 (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) : ℕ :=
  polynomial_count_bound K d H k 0 (4 * 4 ^ (k * polynomial_degree_height_bound d H))

def polynomial_pair_bound_1 (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  polynomial_count_bound K 1 1 2 a b

end Corollaries_1.power_nonresonance
