import Mathlib.Data.Nat.Factorial.Basic
section

namespace ExplicitBounds_1.EffectiveSubspace_1

def kappa32_1 (d : ℕ) : ℕ := 2 * d * (d + 1)

def kappa33_1 (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d

def kappa34_1 (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))

def kappa35_1 (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3

def kappa36_1 (d : ℕ) : ℕ := 2 * d + 2

def pairing_degree_bound_2 (d : ℕ) : ℕ := 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2)

end ExplicitBounds_1.EffectiveSubspace_1
