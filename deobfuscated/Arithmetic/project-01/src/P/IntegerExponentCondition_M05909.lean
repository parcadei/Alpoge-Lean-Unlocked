module
public import P.ExistsChartForParameterFiber_M91011
public import P.IntegerPrimeIndex_M48776

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 MvPolynomial

def integer_exponent_condition {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0

def primitive_zero_sum_radical_bound_1 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → integer_exponent_condition a →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical_1 (∏ j, a j).natAbs : ℝ) ^ κ

def exists_uniform_growth_constants_1 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ κ C : ℝ, primitive_zero_sum_radical_bound_1 n κ C

def characteristic_locus_condition : Prop :=
  ∀ r s : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (x : Fin r → ℕ) (y : Fin s → ℕ),
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → ∑ i, x i ^ N = ∑ j, y j ^ N →
      Finset.univ.val.map x = Finset.univ.val.map y

def exists_injective_bivariate_rat_polynomial : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun p : ℚ × ℚ => eval ![p.1, p.2] f

def uniform_polynomial_estimate_2 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → Function.Injective fun p : ℚ × ℚ => p.1 ^ N + 3 * p.2 ^ N

def polynomial_degree_hypothesis_1 : Prop :=
  ∀ N : ℕ, 13 ≤ N → {v : Fin 4 → ℤ | v 0 ^ N + v 1 ^ N = v 2 ^ N + v 3 ^ N ∧
    Finset.univ.gcd v = 1 ∧ integer_exponent_condition ![v 0 ^ N, v 1 ^ N, -v 2 ^ N, -v 3 ^ N]}.Finite

def polynomial_coefficient_bound_10 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ e : ℝ, 0 < e → ∃ (G : MvPolynomial (Fin n) ℤ) (k : ℕ),
    G.IsHomogeneous k ∧ ¬ (∑ i, X i) ∣ G ∧
    {u : Fin n → ℤ | ∑ i, u i = 0 ∧ Finset.univ.gcd u = 1 ∧ (∀ i, u i ≠ 0) ∧
      (∃ p : Fin n → ℕ, (∀ i, 1 ≤ p i) ∧ ∑ i, (1 : ℝ) / p i ≤ 1 - e ∧
        ∀ i, compatible_with_subfield (p i) (u i).natAbs) ∧ eval u G ≠ 0}.Finite

def polynomial_evaluation_condition_42 : Prop := ∃ κ C : ℝ, κ < 13 / 4 ∧ primitive_zero_sum_radical_bound_1 4 κ C

def polynomial_growth_hypothesis_4 : Prop := parameter_fiber_height_condition → exists_uniform_growth_constants_1

def polynomial_approximation_condition_1 : Prop := exists_uniform_growth_constants_1 → characteristic_locus_condition

def polynomial_degree_hypothesis_7 : Prop := exists_uniform_growth_constants_1 → exists_injective_bivariate_rat_polynomial

def polynomial_family_bound_19 : Prop := polynomial_evaluation_condition_42 → polynomial_degree_hypothesis_1

def polynomial_uniformity_condition_2 : Prop := primitive_zero_sum_radical_bound → polynomial_coefficient_bound_10

def polynomial_vanishing_condition_3 : Prop :=
  ∀ (n : ℕ) (κ κ' C : ℝ), κ ≤ κ' → 0 ≤ C → primitive_zero_sum_radical_bound_1 n κ C → primitive_zero_sum_radical_bound_1 n κ' C

def gcd_mul_pow_dvd_prod_of_gcd_eq_one : Prop :=
  ∀ (n N : ℕ) (c x : Fin n → ℤ), (∀ i, c i ≠ 0) → Finset.univ.gcd x = 1 →
    Finset.univ.gcd (fun i => c i * x i ^ N) ∣ ∏ i, c i

def polynomial_bound_with_constants (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ (c x : Fin n → ℤ) (N : ℕ), (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
    Finset.univ.gcd x = 1 → integer_exponent_condition (fun i => c i * x i ^ N) →
    ∀ H : ℝ, (∀ j, |(x j : ℝ)| ≤ H) →
      ∀ i, |(x i : ℝ)| ^ N ≤ |((∏ j, c j : ℤ) : ℝ)| * C * (|((∏ j, c j : ℤ) : ℝ)| * H ^ n) ^ κ

def polynomial_extension_condition_15 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → gcd_mul_pow_dvd_prod_of_gcd_eq_one → primitive_zero_sum_radical_bound_1 n κ C → polynomial_bound_with_constants n κ C

def polynomial_estimate_at_scale (n : ℕ) (κ : ℝ) : Prop :=
  ∀ c : Fin n → ℤ, (∀ i, c i ≠ 0) → ∀ N : ℕ, (n : ℝ) * κ < N →
    {x : Fin n → ℤ | ∑ i, c i * x i ^ N = 0 ∧ Finset.univ.gcd x = 1 ∧
      integer_exponent_condition (fun i => c i * x i ^ N)}.Finite

def polynomial_dimension_condition_1 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → polynomial_bound_with_constants n κ C → polynomial_estimate_at_scale n κ

def minimal_zero_sum_partition : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
    ∃ B : Finset (Finset (Fin n)), (B : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      B.biUnion id = Finset.univ ∧ ∀ b ∈ B, b.Nonempty ∧ ∑ i ∈ b, a i = 0 ∧
        ∀ s ⊆ b, s.Nonempty → s ≠ b → ∑ i ∈ s, a i ≠ 0

def polynomial_relation_hypothesis_17 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), 0 < n → (∀ i, a i = 1 ∨ a i = -1) → ∑ i, a i = 0 →
    integer_exponent_condition a → n = 2

def polynomial_coefficient_hypothesis_1 : Prop :=
  polynomial_extension_condition_15 → gcd_mul_pow_dvd_prod_of_gcd_eq_one → polynomial_vanishing_condition_3 → minimal_zero_sum_partition → polynomial_relation_hypothesis_17 →
    polynomial_approximation_condition_1

def polynomial_evaluation_hypothesis_3 : Prop :=
  polynomial_extension_condition_15 → gcd_mul_pow_dvd_prod_of_gcd_eq_one → polynomial_vanishing_condition_3 → polynomial_dimension_condition_1 → polynomial_family_bound_19

def polynomial_complexity_condition : Prop := ∀ N : ℕ, 2 ≤ N → ∀ q : ℚ, q ^ N ≠ 3 ∧ q ^ N ≠ -3

def polynomial_relation_hypothesis_7 : Prop :=
  polynomial_extension_condition_15 → gcd_mul_pow_dvd_prod_of_gcd_eq_one → polynomial_vanishing_condition_3 → minimal_zero_sum_partition → polynomial_complexity_condition →
    exists_uniform_growth_constants_1 → uniform_polynomial_estimate_2

def polynomial_elimination_hypothesis_1 : Prop := uniform_polynomial_estimate_2 → exists_injective_bivariate_rat_polynomial

def polynomial_extension_condition_5 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → compatible_with_subfield k m → (naturalRadical_1 m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / k)

def polynomial_reduction_condition_6 : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℤ), naturalRadical_1 (∏ i, u i).natAbs ≤ ∏ i, naturalRadical_1 (u i).natAbs

def uniform_polynomial_hypothesis : Prop :=
  polynomial_extension_condition_5 → polynomial_reduction_condition_6 → polynomial_uniformity_condition_2

end Corollaries_1
