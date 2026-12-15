module
public import P.RelativeFunctionDegree_M46178

@[expose] public section

noncomputable section

namespace Corollaries_1.IntegralPolynomialModules

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1

def polynomial_pair_eval_1 {F : Type} [Field F] (A B : F[X]) (z w : F) : F := z * A.eval w + B.eval w

def dedekind_arithmetic_condition_holds_1 : Prop := linear_discriminant_error_of_separable → differential_exactness_dedekind_property → line_or_circle_with_at_most_four_exceptions

open scoped Classical in
def prime_ideal_condition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F) (A B : F[X])
      (v : HeightOneSpectrum (𝓞 F)) (z : F),
    (∀ ρ ∈ conjugate_coordinate_set τ p, v.valuation F ρ ≤ 1) →
    (∀ ρ ∈ conjugate_coordinate_set τ p, ∀ ρ' ∈ conjugate_coordinate_set τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) →
    (∀ k, v.valuation F (A.coeff k) ≤ 1) → (∀ k, v.valuation F (B.coeff k) ≤ 1) →
    (∀ i, polynomial_pair_eval_1 A B (p i) (τ (p i)) = 0) →
    (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) →
    z ∉ conjugate_coordinate_set τ p → polynomial_pair_eval_1 A B z (τ z) ≠ 0 →
    (1 < v.valuation F z ∨ ∃ ρ ∈ conjugate_coordinate_set τ p, v.valuation F (z - ρ) < 1) →
    (1 : ℝ) ≤ (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
      ((∑ i, (prime_exponent_1 v (z - p i) : ℝ)) + prime_exponent_1 v (polynomial_pair_eval_1 A B z (τ z))) / 2 +
      ∑ ρ ∈ conjugate_coordinate_set τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

open scoped Classical in
def prime_ideal_norm_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ (M : ℕ) (p : Fin M → F) (A B : F[X]),
      (∀ i, polynomial_pair_eval_1 A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ conjugate_coordinate_set τ p →
          polynomial_pair_eval_1 A B z (τ z) ≠ 0 →
          projective_height_1 (rational_polynomial_of_tuple p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (polynomial_pair_eval_1 A B z (τ z))) / 2 +
              ∑ ρ ∈ conjugate_coordinate_set τ p \ Finset.univ.image p, ht (z - ρ) + C

def dedekind_arithmetic_property_7 : Prop :=
  prime_ideal_condition_6 → local_height_and_valuation_data_le_height → tuple_height_weight_le_height → field_element_size_le_height → prime_ideal_distribution_condition_1 →
    prime_ideal_norm_bound

def dedekind_domain_condition_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]) (n : ℕ), A.natDegree ≤ n →
    B.natDegree ≤ n → ∃ c : ℝ, ∀ z w : F, ht (polynomial_pair_eval_1 A B z w) ≤ ht z + n * ht w + c

open scoped Classical in
def ideal_factorization_condition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, automorphism_set_condition_1 τ T →
      ∀ (M n : ℕ) (p : Fin M → F) (A B : F[X]), Function.Injective p → (∀ i, p i ∈ T) →
        n + 8 ≤ M → A.natDegree ≤ n → B.natDegree ≤ n →
          (∀ i, polynomial_pair_eval_1 A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z ∈ T,
            z ∉ conjugate_coordinate_set τ p → polynomial_pair_eval_1 A B z (τ z) ≠ 0 → ht z ≤ C

def dedekind_arithmetic_criterion_2 : Prop :=
  coordinate_height_condition_1 → prime_ideal_norm_bound → dedekind_domain_condition_14 → prime_ideal_distribution_condition_1 → dedekind_height_condition_1 →
    ht_sub_le_add_log_two → dedekind_local_bound_condition → ideal_factorization_condition_5

def dedekind_estimate_condition_1 : Prop :=
  ∀ (K : Type) [Field K] (M n : ℕ) (homogeneous_system_of_integral_extension : Fin M → K × K), M < 2 * (n + 1) →
    ∃ A B : K[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ n ∧ B.natDegree ≤ n ∧
      ∀ i, polynomial_pair_eval_1 A B (homogeneous_system_of_integral_extension i).1 (homogeneous_system_of_integral_extension i).2 = 0

def finite_place_bound_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, automorphism_set_condition_1 τ T → T.Infinite →
      ∃ A B : F[X], A ≠ 0 ∧ IsCoprime A B ∧ {z ∈ T | polynomial_pair_eval_1 A B z (τ z) = 0}.Infinite

def dedekind_arithmetic_hypothesis_5 : Prop :=
  dedekind_estimate_condition_1 → ideal_factorization_condition_5 → finite_place_bound_11

def finite_place_condition_11 : Prop :=
  ∀ (K : Type) [Field K] (A B : K[X]) (n : ℕ), IsCoprime A B → 1 ≤ n →
    max A.natDegree B.natDegree = n → ∃ u v : K[X], u * A + v * B = 1 ∧
      u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1

def local_integrality_condition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]), IsCoprime A B → ∃ c : ℝ, ∀ w : F,
    A.eval w ≠ 0 → (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + c

def dedekind_arithmetic_relation : Prop := finite_place_condition_11 → local_integrality_condition_5

def number_field_valuation_bound_46 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (A B : F[X]), A ≠ 0 →
    IsCoprime A B → {z ∈ T | polynomial_pair_eval_1 A B z (τ z) = 0}.Infinite →
      A.natDegree ≤ 1 ∧ B.natDegree ≤ 1

def dedekind_arithmetic_bound_holds : Prop := local_integrality_condition_5 → dedekind_height_condition_1 → number_field_valuation_bound_46

def number_field_ideal_condition_1 : Prop :=
  ∀ (S : Set ℂ) (a b α β γ δ : ℂ), a ≠ 0 → (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) →
    {z ∈ S | α * (a * z + b) * starRingEnd ℂ (a * z + b) + β * (a * z + b) +
      γ * starRingEnd ℂ (a * z + b) + δ = 0}.Infinite →
      (∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧ (S ∩ complex_region_1 a' b' c').Infinite) ∨
        ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def uniform_ideal_bound_7 : Prop :=
  ∀ S : Set ℂ, complex_set_condition_1 S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ complex_region_1 a b c).Infinite) ∨
      ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def dedekind_arithmetic_estimate_6 : Prop :=
  BoundedIntegralPolynomialData → finite_place_bound_11 → number_field_valuation_bound_46 → number_field_ideal_condition_1 →
    uniform_ideal_bound_7

def dedekind_arithmetic_principle_1 : Prop := uniform_ideal_bound_7 → large_prime_tail_condition

end Corollaries_1.IntegralPolynomialModules
