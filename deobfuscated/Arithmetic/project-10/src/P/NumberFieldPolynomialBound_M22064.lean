module
public import P.BoundedIntegerPairs_M38960

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 MeasureTheory

def prime_measure_bound_14 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V → ∀ m : ℕ, 1 ≤ m → ∀ A b : ℤ,
    |(({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * weierstrass_invariant A B ∧
        ((σ * weierstrass_invariant A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - prime_measure_weight σ V A / m| ≤ 2

def prime_density_condition : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V →
    (∀ a : ℝ, 0 ≤ prime_measure_weight σ V a ∧ prime_measure_weight σ V a ≤ V ^ ((1 : ℝ) / 2)) ∧
    ∃ c : ℝ, MonotoneOn (prime_measure_weight σ V) (Set.Iic c) ∧ AntitoneOn (prime_measure_weight σ V) (Set.Ici c)

def prime_local_density : Prop :=
  ∀ (g : ℝ → ℝ) (M c : ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ M) → MonotoneOn g (Set.Iic c) →
    AntitoneOn g (Set.Ici c) → ∀ m : ℕ, 1 ≤ m → ∀ a l r : ℤ,
      |∑ A ∈ Finset.Icc l r with A ≡ a [ZMOD m], g A - (∑ A ∈ Finset.Icc l r, g A) / m| ≤ 4 * M

def prime_measure_comparison_1 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V Z : ℝ, 1 ≤ V → V ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ,
    |(({q : ℤ × ℤ | q ∈ integer_pair_region σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) :
        ℝ) - real_weight_of_int σ * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def prime_measure_condition_35 : Prop :=
  prime_measure_bound_14 → prime_density_condition → prime_local_density → signed_region_volume_sum_error_bound → finite_measure_hypothesis_1 → planar_volume_tail_bound →
    integer_pair_region_finite → prime_measure_comparison_1

def number_field_polynomial_bound_1 : Prop :=
  ∀ V Z : ℝ, 0 < V → V ≤ Z → 1 ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ, ∀ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ weierstrass_invariant q.1 q.2 ≠ 0 ∧ ((|weierstrass_invariant q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]) →
    |(S.card : ℝ) - sum_weights_at_one_and_neg_one * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      16 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def number_field_polynomial_bound_of_lift : Prop := prime_measure_comparison_1 → finite_measure_hypothesis_1 → number_field_polynomial_bound_1

def moebius_sieve_error : Prop :=
  ∀ (m k l : ℕ) (φ : ℤ → ℤ → ℝ), integer_pair_weight_condition m φ →
    ∑ a ∈ Finset.range (m * k), ∑ b ∈ Finset.range (m * l), φ a b =
      k * l * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b

def prime_volume_condition : Prop :=
  ∀ (m n : ℕ) (φ ψ : ℤ → ℤ → ℝ), 1 ≤ m → 1 ≤ n → m.Coprime n → integer_pair_weight_condition m φ →
    integer_pair_weight_condition n ψ →
    lattice_pair_sum (m * n) (fun A B => φ A B * ψ A B) = lattice_pair_sum m φ * lattice_pair_sum n ψ

def prime_measure_bound_condition : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n ≤ M →
    lattice_pair_sum (p ^ M) (fun A B => prop_indicator (prime_pair_condition_1 p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ n

def prime_measure_estimate_2 : Prop := moebius_sieve_error → prime_measure_bound_condition

def congruence_indicator_lattice_sum_formula : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ i j M : ℕ, i ≤ M → j ≤ M →
    lattice_pair_sum (p ^ M) (fun A B => prop_indicator (prime_pow_dvd_pair p i j A B)) = 1 / (p : ℝ) ^ (i + j)

def prime_curve_indicator_lattice_sum_formula : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n + 6 ≤ M →
    lattice_pair_sum (p ^ M) (fun A B => prop_indicator (prime_curve_condition p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (n + 5)

def prime_measure_comparison_2 : Prop := moebius_sieve_error → prime_measure_bound_condition → prime_curve_indicator_lattice_sum_formula

def prime_measure_condition_19 : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ k M : ℕ, k ≤ M →
    lattice_pair_sum (p ^ M)
        (fun A B => prop_indicator (prime_pair_condition p A B ∧ (p : ℤ) ^ k ∣ weierstrass_invariant A B)) ≤
      (p : ℝ) ^ 12 / (p : ℝ) ^ k

def sum_divisors_eq_prod_prime_power_sums : Prop :=
  ∀ (R : Type) [CommSemiring R] (g : ℕ → ℕ → R), (∀ p, g p 0 = 1) → ∀ M : ℕ, M ≠ 0 →
    ∑ n ∈ M.divisors, n.factorization.prod g =
      ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e

end Corollaries_1.ConductorCount_1
