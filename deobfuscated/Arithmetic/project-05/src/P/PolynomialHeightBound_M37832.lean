module
public import P.IntegerPolynomialBoundCondition_M30877
public import P.PrimePolynomialRealBound_M01450

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial w_arith.FinitePolynomialEstimates

def polynomial_height_bound_3 (r H A : ℕ) : ℕ := (3 * (r + 1) * (H + 1)) ^ (16 * r * (A + 1))

def affine_polynomial_height_bound (l₀ M : ℕ) : ℕ := 40 * (l₀ + 1) + 4 * M + 4

def coefficient_bound_of_doubled_height (r H A : ℕ) : ℕ := affine_polynomial_height_bound (2 * H + 2) (polynomial_height_bound_3 r H A)

def finite_root_condition : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ (H : ℝ) + 1

def separable_shift_product : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (f.map (Int.castRingHom ℚ)).Separable → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ((2 * H + 2 : ℕ) : ℤ) < |s - t|) → ((relation_endomorphism f S).map (Int.castRingHom ℚ)).Separable

def relation_endomorphism_coeff_log_bound : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((relation_endomorphism f S).coeff i : ℝ)|) ≤
      J * Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) + J * f.natDegree * Real.log (1 + W)

def log_threshold_lower_bound : Prop :=
  ∀ r H A : ℕ, 1 ≤ r →
    2 * ((A : ℝ) * (1 + 3 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 3 * r * Real.log 2)) <
        Real.log (polynomial_height_bound_3 r H A) ∧
      12 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 12 * r * Real.log 3 + 1 < Real.log (polynomial_height_bound_3 r H A)

def exclude_three_shifted_values : Prop :=
  ∀ (f : ℤ[X]) (H A l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    polynomial_approximation_bound_1 (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((relation_endomorphism f S).map (Int.castRingHom ℚ)).Separable) →
    ∀ m s t : ℕ, polynomial_height_bound_3 f.natDegree H A ≤ m → l₀ < s → s + l₀ < t →
      (t : ℝ) ≤ (m : ℝ) ^ prime_polynomial_real_bound_1 f.natDegree A → ¬ (indexed_integer_polynomial_condition f m ∧ indexed_integer_polynomial_condition f (m + s) ∧ indexed_integer_polynomial_condition f (m + t))

open scoped Classical in
def finite_polynomial_family_condition_2 : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ (affine_polynomial_height_bound l₀ M : ℝ) * (X : ℝ) ^ (1 - η)

def explicit_coefficient_threshold : Prop := integer_polynomial_bound_condition_1 coefficient_bound_of_doubled_height

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
