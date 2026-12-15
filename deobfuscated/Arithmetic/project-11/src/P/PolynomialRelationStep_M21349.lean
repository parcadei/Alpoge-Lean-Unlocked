import P.WeightedHomogeneousMonic_M58935

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial

section
variable {K : Type} [Field K]

def iterated_polynomial_condition_1 (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n

def differentiate_coefficients (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)

def polynomial_relation_step (G u : K[X][X]) : K[X][X] := derivative G * differentiate_coefficients u - differentiate_coefficients G * derivative u

abbrev iterated_polynomial (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure MonicDegreeHypotheses (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  scaled_polynomial_data : iterated_polynomial_condition_1 a (a * N) G
  irreducible : Irreducible G
  discr_basis_eq : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  nat_degree_delta : Δ.natDegree = a * N * (N - 1)
  quadratic_size_condition : iterated_polynomial_condition_1 a (a * (N - 1) * (N - 1)) b
  dvd_const_sub_mul_derivative : G ∣ C Δ - b * derivative G
  auxiliary_polynomial_bound_3 : iterated_polynomial_condition_1 a (p * a * N) c
  derivative_eq_frobenius_sub : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  coeff_derivative_eq_frobenius_sub : differentiate_coefficients c = differentiate_coefficients G ^ p * iterated_polynomial p - G ^ (p - 1) * differentiate_coefficients G
  exists_polynomials_for_divisors : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ →
    h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * differentiate_coefficients G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def prime_cutoff_bound (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs definable_chart_fiber_condition R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * definable_chart_fiber_condition - b ^ p * differentiate_coefficients G ^ p * qs - R'

def polynomial_congruence_condition_2 (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  iterated_polynomial_condition_1 a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧
    iterated_polynomial_condition_1 a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'

def bivariate_eval (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

end

def ideal_degree_bound_2 (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def prime_power_degree_bound (p a N : ℕ) : ℕ := p * (a * N + 2)

def number_field_polynomial_hypothesis_1 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a m v → iterated_polynomial_condition_1 a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a n v →
    iterated_polynomial_condition_1 a n (u + v) ∧ iterated_polynomial_condition_1 a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a (n - 1) (differentiate_coefficients u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → iterated_polynomial_condition_1 a (a * N) G →
    iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a n (u %ₘ G) ∧ iterated_polynomial_condition_1 a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 →
    (iterated_polynomial_condition_1 a (n + h.natDegree) (C h * u) ↔ iterated_polynomial_condition_1 a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), iterated_polynomial_condition_1 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def prime_polynomial_condition_43 : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
  G₁.Monic → G₂.Monic → G.natDegree = N → iterated_polynomial_condition_1 a (a * N : ℕ) G →
  iterated_polynomial_condition_1 a (a * G₁.natDegree : ℕ) G₁ ∧ iterated_polynomial_condition_1 a (a * G₂.natDegree : ℕ) G₂

def root_translation_condition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]), MonicDegreeHypotheses p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)})
      (AdjoinRoot.mk G (differentiate_coefficients G ^ p)))))

end ExplicitBounds_1.Curves_1
