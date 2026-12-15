module
public import P.GrowthBoundCondition_M23405
public import P.RecursiveParameterBound_M59402
public import P.PowerfulPartMulRadicalSqBound_M81656
public import P.PrimeProductBound_M81849

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 Polynomial w_arith.FiniteIndexFilters

def prime_estimate_bound (R : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (R f.natDegree H j : ℝ) * (naturalRadical_1 (f.eval m).natAbs : ℝ)

def prime_estimate_of_table_bound : Prop := ∀ T : ℕ → ℕ → ℕ, uniform_table_bound T → prime_estimate_bound (recursive_parameter_bound_2 T)

def rising_factorial_coeff_bound : Prop :=
  ∀ (k i : ℕ), |(∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1) : ℤ[X])).coeff i| ≤
    ((Nat.factorial (k + 1) : ℕ) : ℤ)

def prime_degree_condition_1 : Prop :=
  rising_factorial_coeff_bound → ∀ R : ℕ → ℕ → ℕ → ℕ, prime_estimate_bound R →
    consecutive_product_radical_bound (fun k j => R k (Nat.factorial (k + 1)) j + 1)

def prime_counting_bound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (prime_level_bound_1 m : ℝ)) ≤ (C k j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1))

def effective_polynomial_sieve_bound : Prop :=
  powerful_part_mul_radical_sq_bound → finite_selection_condition_1 → ∀ c : ℕ → ℕ → ℕ, consecutive_product_radical_bound c →
    prime_counting_bound (indexed_growth_bound c)

def prime_coefficient_condition : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ m : ℤ, m ≠ 0 →
    |((f.eval m : ℤ) : ℝ)| ≤ ((f.natDegree + 1) * H : ℕ) * |(m : ℝ)| ^ f.natDegree

def polynomial_prime_threshold (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℕ) (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      (modify_ideal S (f.eval m).natAbs : ℝ) ≤
        ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) * (C f.natDegree H j : ℝ) *
          |(m : ℝ)| ^ (1 + 1 / ((j : ℝ) + 1))

def prime_sieve_bound_transfer : Prop :=
  prime_product_bound → prime_coefficient_condition → ∀ R : ℕ → ℕ → ℕ → ℕ, prime_estimate_bound R →
    polynomial_prime_threshold (scaled_recursive_bound R)

def computable_recursive_and_iterated_bounds : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T →
    Computable (fun x : ℕ × ℕ × ℕ => recursive_parameter_bound_2 T x.1 x.2.1 x.2.2) ∧
      Computable₂ (iterated_bound T) ∧ Computable₂ (iterated_index_bound_1 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => height_iteration_bound_1 T x.1 x.2.1 x.2.2)

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
