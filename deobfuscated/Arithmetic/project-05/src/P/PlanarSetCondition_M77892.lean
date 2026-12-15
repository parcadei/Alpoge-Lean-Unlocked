module
public import P.LogParameterIntegrality_M95130

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField Module Polynomial

def planar_set_condition_1 (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

def coordinate_height_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → separable_polynomial_estimate_condition F

def buchi_integer_squares_conjecture : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def uniform_nonpowerful_value_condition : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → integer_ideal_condition (f.eval (i : ℤ))

def monic_power_values_force_shifted_power : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def rational_distance_set_algebraicity : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
      ∀ p ∈ S, MvPolynomial.eval (fun i => p i) P = 0

def planar_set_not_dense : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S → ¬ Dense S

def mv_polynomial_height_condition_1 : Prop := differential_exactness_dedekind_prime_condition → buchi_integer_squares_conjecture

def mv_polynomial_degree_condition_2 : Prop := differential_exactness_dedekind_prime_condition → uniform_nonpowerful_value_condition

def mv_polynomial_coefficient_bound : Prop := differential_exactness_dedekind_prime_condition → monic_power_values_force_shifted_power

def mv_polynomial_evaluation_condition : Prop := coordinate_height_condition_1 → rational_distance_set_algebraicity

def mv_polynomial_vanishing_condition : Prop := linear_discriminant_error_of_separable → rational_distance_set_algebraicity

def mv_polynomial_size_bound : Prop := linear_discriminant_error_of_separable → planar_set_not_dense

end Corollaries_1
