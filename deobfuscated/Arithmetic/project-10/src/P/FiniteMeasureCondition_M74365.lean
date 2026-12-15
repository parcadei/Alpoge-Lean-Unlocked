module
public import P.QuadraticFieldConjugateHeightBound_M54363

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

open AbcStatement_1 MeasureTheory

def finite_measure_hypothesis_1 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    volume (signed_region_1 σ 1) ≠ ⊤ ∧ 0 < real_weight_of_int σ ∧ real_weight_of_int σ ≤ 1 ∧
    ∀ X : ℝ, 0 < X → (volume (signed_region_1 σ X)).toReal = real_weight_of_int σ * X ^ ((5 : ℝ) / 6)

def planar_volume_tail_bound : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 < X → X ≤ Z →
    volume {p : ℝ × ℝ | p ∈ signed_region_1 σ X ∧ Z < |p.1| ^ 3} ≤
      ENNReal.ofReal (X * Z ^ (-(1 : ℝ) / 6))

def finite_measure_condition_1 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 0 ≤ X → ∀ A : ℤ,
    {B : ℤ | 0 < σ * weierstrass_invariant A B ∧ ((σ * weierstrass_invariant A B : ℤ) : ℝ) ≤ X}.Finite ∧
    |(({B : ℤ | 0 < σ * weierstrass_invariant A B ∧ ((σ * weierstrass_invariant A B : ℤ) : ℝ) ≤ X}.ncard : ℕ) : ℝ) -
      prime_measure_weight σ X A| ≤ 2

def signed_region_volume_sum_error_bound : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ),
        prime_measure_weight σ X A - (volume (signed_region σ X Z)).toReal| ≤ 4 * X ^ ((1 : ℝ) / 2)

def integer_pair_region_finite : Prop := ∀ (σ : ℤ) (X Z : ℝ), (integer_pair_region σ X Z).Finite

def finite_measure_condition_2 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |(((integer_pair_region σ X Z).ncard : ℕ) : ℝ) - (volume (signed_region σ X Z)).toReal| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + X ^ ((1 : ℝ) / 2))

def measurable_finset_condition : Prop := finite_measure_condition_1 → signed_region_volume_sum_error_bound → integer_pair_region_finite → finite_measure_condition_2

def finite_measure_estimate_7 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 ≤ Z → ∀ M : ℕ, X < ((M : ℝ) + 1) ^ 12 →
    (({q : ℤ × ℤ | q ∈ integer_pair_region σ X Z ∧ szpiro_pair_condition q.1 q.2}.ncard : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 M, ArithmeticFunction.moebius d *
        (((integer_pair_region σ (X / (d : ℝ) ^ 12) (Z / (d : ℝ) ^ 12)).ncard : ℕ) : ℤ)

def finite_measure_condition_10 : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 - 1 / prime_measure_scale_1| ≤
      1 / (M : ℝ) ^ 9

def finite_measure_bound : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 1 ≤ X →
    |(({q : ℤ × ℤ | q ∈ integer_pair_region σ X (X ^ 2) ∧ szpiro_pair_condition q.1 q.2}.ncard : ℕ) : ℝ) -
        real_weight_of_int σ / prime_measure_scale_1 * X ^ ((5 : ℝ) / 6)| ≤
      (512 * real_weight_of_int σ + 20) * X ^ ((2 : ℝ) / 3)

def finite_volume_condition : Prop :=
  finite_measure_hypothesis_1 → planar_volume_tail_bound → finite_measure_condition_2 → integer_pair_region_finite → finite_measure_estimate_7 →
    finite_measure_condition_10 → finite_measure_bound

def finite_measure_majorant (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, szpiro_pair_condition q.1 q.2 ∧ 0 < σ * weierstrass_invariant q.1 q.2 ∧
      ((σ * weierstrass_invariant q.1 q.2 : ℤ) : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def finite_measure_condition_30 : Prop := ∀ C : ℕ → ℕ, uniform_finite_set_bound C → finite_measure_majorant C

def finite_measure_condition_4 : Prop :=
  ∀ C : ℕ → ℕ, finite_measure_bound → finite_measure_hypothesis_1 → integer_pair_region_finite → finite_measure_majorant C →
    finite_set_estimate_family (derived_measure_bound C)

end Corollaries_1.PrimeWeights_3
