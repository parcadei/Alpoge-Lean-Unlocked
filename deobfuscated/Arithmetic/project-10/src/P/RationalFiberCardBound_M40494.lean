module
public import P.QuadraticFieldConjugateHeightBound_M54363

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

open AbcStatement_1

def effective_count_condition_1 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → weierstrass_invariant A B ≠ 0 →
    0 < (integer_pair_indices A B).1 ∧ 0 < (integer_pair_indices A B).2 ∧
    (integer_pair_indices A B).1.Coprime (integer_pair_indices A B).2 ∧
    ((integer_pair_indices A B).1 + (integer_pair_indices A B).2) * integer_pair_bound_2 A B =
      max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (weierstrass_invariant A B).natAbs ∧
    (integer_pair_indices A B).1 * (integer_pair_indices A B).2 * ((integer_pair_indices A B).1 + (integer_pair_indices A B).2) *
      integer_pair_bound_2 A B ^ 3 = 4 * A.natAbs ^ 3 * (27 * B.natAbs ^ 2) * (weierstrass_invariant A B).natAbs

def effective_count_condition : Prop :=
  ∀ A B : ℤ, szpiro_pair_condition A B → A ≠ 0 → B ≠ 0 → weierstrass_invariant A B ≠ 0 →
    naturalRadical_1 ((integer_pair_indices A B).1 * (integer_pair_indices A B).2 * ((integer_pair_indices A B).1 + (integer_pair_indices A B).2)) *
        integer_pair_bound_2 A B * integral_height A B ≤
      combined_arithmetic_bound * integer_pair_modulus A B * A.natAbs * B.natAbs

def effective_size_bound : Prop := effective_count_condition_1 → effective_count_condition

def computable_finset_estimate : Prop :=
  ∀ A B : ℤ, szpiro_pair_condition A B → A ≠ 0 → B ≠ 0 → weierstrass_invariant A B ≠ 0 →
    (naturalRadical_1 ((integer_pair_indices A B).1 * (integer_pair_indices A B).2 * ((integer_pair_indices A B).1 + (integer_pair_indices A B).2)) :
        ℝ) * integral_height A B ≤
      combined_arithmetic_bound * integer_pair_modulus A B * (((integer_pair_indices A B).1 + (integer_pair_indices A B).2 : ℕ) : ℝ) *
        (integer_pair_scale A B : ℝ) ^ (-(1 : ℝ) / 6) ∧
    (integer_pair_indices A B).1 + (integer_pair_indices A B).2 ≤ 31 * integer_pair_scale A B

def finite_enumeration_condition_2 : Prop := effective_count_condition_1 → effective_count_condition → computable_finset_estimate

def effective_finset_bound (K : ℕ → ℕ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (naturalRadical_1 (a * b * (a + b)) : ℝ) ≤ L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6) →
    ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) ^ 7 * L ^ 8

def computable_majorant_condition : Prop := ∀ K : ℕ → ℕ, number_field_estimate K → effective_finset_bound K

def rational_fiber_card_bound : Prop :=
  ∀ (a b s : ℕ) (F : Finset (ℤ × ℤ)),
    (∀ q ∈ F, szpiro_pair_condition q.1 q.2 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ weierstrass_invariant q.1 q.2 ≠ 0 ∧
      integer_pair_indices q.1 q.2 = (a, b) ∧ integral_height q.1 q.2 = s) →
    F.card ≤ 6 * 2 ^ (6 * a * b * (a + b)).primeFactors.card

def computable_finset_condition : Prop := effective_count_condition_1 → rational_fiber_card_bound

def finite_computability_condition_2 : Prop :=
  ∀ n m : ℕ, 1 ≤ m →
    (2 : ℝ) ^ m.primeFactors.card ≤ two_parameter_polynomial_degree_bound n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def joint_effective_bound (K C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ s : ℕ, 1 ≤ s → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, model_range_condition X Z q.1 q.2 ∧ integral_height q.1 q.2 = s) →
    (S.card : ℝ) ≤
      affine_index_majorant_product K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s

def effective_cardinality_condition : Prop :=
  computable_finset_estimate → rational_fiber_card_bound → finite_computability_condition_2 → ∀ K C : ℕ → ℕ, number_field_estimate K →
    effective_finset_bound K → uniform_measure_bound C → joint_effective_bound K C

def effective_finset_bound_1 : Prop :=
  computable_finset_estimate → ∀ K C : ℕ → ℕ, effective_finset_bound K → joint_effective_bound K C →
    uniform_finite_set_bound (combined_measure_bound K C)

def finite_computability_condition_1 : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, szpiro_pair_condition q.1 q.2 ∧ (q.1 = 0 ∨ q.2 = 0) ∧ weierstrass_invariant q.1 q.2 ≠ 0 ∧
      (integer_pair_modulus q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ measure_partition_size n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))

def finite_search_bound : Prop := finite_computability_condition_2 → finite_computability_condition_1

def integer_pair_count_bound : Prop :=
  ∀ Z : ℝ, 1 ≤ Z → ∀ S : Finset (ℤ × ℤ), (∀ q ∈ S, (integer_pair_scale q.1 q.2 : ℝ) ≤ Z) →
    (S.card : ℝ) ≤ 9 * Z ^ ((5 : ℝ) / 6)

def computable_card_bound : Prop :=
  ∀ C : ℕ → ℕ, uniform_finite_set_bound C → finite_computability_condition_1 → integer_pair_count_bound → dedekind_ideal_count_condition (combined_growth_bound_1 C)

def finite_computation_condition : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → model_arithmetic_size A B ≤ 6912 * integer_pair_scale A B

def finite_search_condition : Prop :=
  ∀ C₁ C₂ : ℕ → ℕ, uniform_finite_set_bound C₁ → dedekind_ideal_count_condition C₂ → finite_computation_condition →
    finite_set_bound_family (combined_measure_bound_1 C₁ C₂)

def finite_computation_bound : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (combined_measure_bound K C) ∧ Computable (combined_growth_bound_1 (combined_measure_bound K C)) ∧
    Computable (combined_measure_bound_1 (combined_measure_bound K C) (combined_growth_bound_1 (combined_measure_bound K C))) ∧
    Computable (derived_measure_bound (combined_measure_bound K C))

end Corollaries_1.PrimeWeights_3
