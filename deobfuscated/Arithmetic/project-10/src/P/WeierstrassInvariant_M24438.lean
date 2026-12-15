module
public import P.EtaleSolution_M71087

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

open AbcStatement_1 MeasureTheory

def weierstrass_invariant (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

def szpiro_pair_condition (A B : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def integer_pair_modulus (A B : ℤ) : ℕ :=
  ∏ p ∈ (weierstrass_invariant A B).natAbs.primeFactors with 5 ≤ p, if (p : ℤ) ∣ A then p ^ 2 else p

def integer_pair_scale (A B : ℤ) : ℕ := max (A.natAbs ^ 3) (B.natAbs ^ 2)

def integer_pair_bound_2 (A B : ℤ) : ℕ := Nat.gcd (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)

def left_integer_parameter (A B : ℤ) : ℤ := 4 * A ^ 3 / (integer_pair_bound_2 A B : ℤ)

def right_integer_parameter (A B : ℤ) : ℤ := 27 * B ^ 2 / (integer_pair_bound_2 A B : ℤ)

def integer_pair_weight_1 (A B : ℤ) : ℤ := left_integer_parameter A B + right_integer_parameter A B

def integer_pair_indices (A B : ℤ) : ℕ × ℕ :=
  if 0 < left_integer_parameter A B then ((left_integer_parameter A B).natAbs, (right_integer_parameter A B).natAbs)
  else if 0 < integer_pair_weight_1 A B then ((integer_pair_weight_1 A B).natAbs, (left_integer_parameter A B).natAbs)
  else ((right_integer_parameter A B).natAbs, (integer_pair_weight_1 A B).natAbs)

def integral_height (A B : ℤ) : ℕ :=
  ∏ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors with
    (5 : ℕ) ≤ p ∧ ¬ ((p : ℕ) : ℤ) ∣ left_integer_parameter A B * right_integer_parameter A B * integer_pair_weight_1 A B, p

def local_rational_factor (A B : ℤ) : ℚ := ((6912 * A ^ 3 : ℤ) : ℚ) / (weierstrass_invariant A B : ℚ)

def model_arithmetic_size (A B : ℤ) : ℕ := max (local_rational_factor A B).num.natAbs (local_rational_factor A B).den

def model_range_condition (X Z : ℝ) (A B : ℤ) : Prop :=
  szpiro_pair_condition A B ∧ A ≠ 0 ∧ B ≠ 0 ∧ weierstrass_invariant A B ≠ 0 ∧
    (integer_pair_modulus A B : ℝ) ≤ X ∧ Z ≤ (integer_pair_scale A B : ℝ)

def signed_region_1 (σ : ℤ) (X : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ∧ (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ≤ X}

def signed_region (σ : ℤ) (X Z : ℝ) : Set (ℝ × ℝ) := {p | p ∈ signed_region_1 σ X ∧ |p.1| ^ 3 ≤ Z}

noncomputable def real_weight_of_int (σ : ℤ) : ℝ := (volume (signed_region_1 σ 1)).toReal

noncomputable def prime_measure_weight (σ : ℤ) (X a : ℝ) : ℝ :=
  (volume {b : ℝ | (a, b) ∈ signed_region_1 σ X}).toReal

noncomputable def prime_measure_scale_1 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 10

def integer_pair_region (σ : ℤ) (X Z : ℝ) : Set (ℤ × ℤ) :=
  {q | 0 < σ * weierstrass_invariant q.1 q.2 ∧ ((σ * weierstrass_invariant q.1 q.2 : ℤ) : ℝ) ≤ X ∧
    ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z}

def number_field_estimate (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)

def uniform_measure_bound (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (naturalRadical_1 (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C n * Y * X ^ (1 / ((n : ℝ) + 1))

def multivariate_degree_condition : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (naturalRadical_1 (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C * Y * X ^ η

def combined_arithmetic_bound : ℕ := 2 ^ 12 * 3 ^ 14

def two_parameter_polynomial_degree_bound (n : ℕ) : ℕ := 2 ^ 2 ^ (n + 1)

def prime_threshold_2 (K : ℕ → ℕ) : ℕ := max 2 (K 34 ^ 7 * (31 * combined_arithmetic_bound) ^ 8)

def affine_index_majorant_product (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  36 * combined_arithmetic_bound * two_parameter_polynomial_degree_bound (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79)) *
    prime_threshold_2 K

def combined_measure_bound (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  affine_index_majorant_product K C n * (1 + combined_arithmetic_bound * prime_threshold_2 K + 36 * (n + 1))

def measure_partition_size (n : ℕ) : ℕ := 104 * two_parameter_polynomial_degree_bound (3 * n + 2) ^ 3

def combined_growth_bound_1 (C : ℕ → ℕ) (n : ℕ) : ℕ := measure_partition_size n + 9 + C n

def combined_measure_bound_1 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 5 * (C₁ n + C₂ n)

def derived_measure_bound (C : ℕ → ℕ) (n : ℕ) : ℕ := 1044 + C n

end Corollaries_1.PrimeWeights_3
