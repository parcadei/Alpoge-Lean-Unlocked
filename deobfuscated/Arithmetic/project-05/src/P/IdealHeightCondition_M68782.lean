module
public import P.PolynomialModulusBound_M80554

@[expose] public section

noncomputable section

namespace Corollaries_1

open Polynomial Finset Real Filter Topology

def weighted_homogeneity_condition_1 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    short_interval_power_free_asymptotic f k

def weighted_homogeneity_of_integrality_1 : Prop := separable_polynomial_radical_lower_bound_1 → weighted_homogeneity_condition_1

def multivariate_polynomial_relation_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < polynomial_density f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

def infinite_power_free_values_of_local_conditions : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      {m : ℤ | integer_degree_condition_1 k (f.eval m)}.Infinite

def polynomial_specialization_condition_28 : Prop := separable_polynomial_radical_lower_bound_1 → infinite_power_free_values_of_local_conditions

open scoped Classical in
def squarefree_count_short_interval_asymptotic : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(#{m ∈ Ioc N (N + H) | Squarefree m} : ℝ) - 6 / π ^ 2 * H| ≤ δ * H

def number_ring_arithmetic_bound : Prop := separable_polynomial_radical_lower_bound_1 → squarefree_count_short_interval_asymptotic

def squarefree_polynomial_power_free_asymptotic : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ k : ℕ, 2 ≤ k → polynomial_box_count_asymptotic F k

def multivariate_polynomial_criterion_52 : Prop := differential_exactness_dedekind_prime_condition → squarefree_polynomial_power_free_asymptotic

def polynomial_density_euler_product_tendsto : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => poly_growth_bound F k z) atTop (𝓝 (polynomial_coefficient_norm F k))

def polynomial_lattice_condition_2 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    ((#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) - 1) |
        ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} : ℕ) : ℝ) =
      ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ^ n * poly_growth_bound F k z

open scoped Classical in
def number_ring_arithmetic_condition_2 : Prop :=
  ∀ (n : ℕ) (P : (Fin n → ℤ) → Prop) (Q : ℕ), 0 < Q →
    (∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x) →
    ∀ (a b : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) →
      |(#{x ∈ Icc a b | P x} : ℝ) -
          #(Icc a b) * (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | P x} : ℝ) / (Q : ℝ) ^ n|
        ≤ 2 * n * Q / L * #(Icc a b)

def polynomial_index_of_admissibility : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → polynomial_admissibility F → polynomial_box_count_asymptotic F k

def plane_polynomial_condition_1 : Prop :=
  polynomial_density_euler_product_tendsto → polynomial_lattice_condition_2 → number_ring_arithmetic_condition_2 → polynomial_index_of_admissibility

def separable_derivative_bezout_condition : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R[X]), (f.map (algebraMap R K)).Separable →
      ∃ (u v : R[X]) (D : R), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def number_field_ideal_condition_4 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k →
    u * f + v * derivative f = Polynomial.C D → ¬ (p : ℤ) ∣ D →
      polynomial_modulus_bound f (p ^ k) ≤ f.natDegree

open scoped Classical in
def ideal_height_condition_3 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D →
    ∀ (a : ℤ) (H z : ℕ), 1 ≤ z →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ 3 * f.natDegree * H / z

def uniform_prime_estimate : Prop := number_field_ideal_condition_4 → ideal_height_condition_3

def polynomial_lifting_condition : Prop :=
  ∀ (S : Finset ℤ) (a : ℤ) (H l J j : ℕ), 0 < l → S ⊆ Ioc a (a + H) →
    J * #S ≤ j * (H + J * l) +
      J * #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
        j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}}

open scoped Classical in
def large_prime_square_progression_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ, ∃ C : ℝ,
    ∀ (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * l : ℕ)) ≠ 0) →
      P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} ≤
        C * (|(m : ℝ)| + 1) ^ 2

def polynomial_system_of_integrality : Prop := separable_polynomial_radical_lower_bound_1 → large_prime_square_progression_bound

def admissible_of_separable_integer_polynomial : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → admissible_integer_polynomial f

def specialization_of_lifting_and_system : Prop :=
  separable_derivative_bezout_condition → ideal_height_condition_3 → polynomial_lifting_condition → large_prime_square_progression_bound → admissible_of_separable_integer_polynomial

def univariate_admissibility_and_order_transfer : Prop :=
  ∀ f : ℤ[X], (admissible_integer_polynomial f → polynomial_admissibility (univariate_to_mv_polynomial f)) ∧
    ∀ k : ℕ, 1 ≤ k → polynomial_box_count_asymptotic (univariate_to_mv_polynomial f) k → short_interval_power_free_asymptotic f k

def polynomial_relation_of_ideal_condition : Prop :=
  separable_derivative_bezout_condition → number_field_ideal_condition_4 → multivariate_polynomial_relation_condition

def auxiliary_dedekind_bound_condition : Prop := polynomial_density X 2 = 6 / π ^ 2

def multivariate_degree_condition_3 : Prop :=
  polynomial_index_of_admissibility → univariate_admissibility_and_order_transfer → admissible_of_separable_integer_polynomial → weighted_homogeneity_condition_1

def polynomial_support_condition_25 : Prop :=
  weighted_homogeneity_condition_1 → multivariate_polynomial_relation_condition → infinite_power_free_values_of_local_conditions

def multivariate_coefficient_condition_7 : Prop :=
  weighted_homogeneity_condition_1 → auxiliary_dedekind_bound_condition → squarefree_count_short_interval_asymptotic

end Corollaries_1
