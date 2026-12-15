module
public import P.LaurentMonomial_M37901

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def polynomial_root_bound_condition : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℂ), all_coordinates_norm_one x → ∀ η : ℝ, 0 < η → ∀ M : ℕ,
    ∃ p : ℕ, M ≤ p ∧ 0 < p ∧ ∀ j, ‖x j ^ p - 1‖ < η

def real_moments_restrict_to_norm_shell : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ), Function.Injective z → (∀ m, (exponential_power_sum e z m).im = 0) →
    ∀ (R : ℝ) (m : ℕ), (scaled_exponential_sum e z R m).im = 0

def number_field_polynomial_bound_condition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (a b : K) (h : ℕ), a ≠ 0 → b ≠ 0 →
    number_field_height a ≤ h → number_field_height b ≤ h → ‖σ a‖ < ‖σ b‖ →
    ‖σ a‖ ≤ (1 - 1 / (skolem_positivity_bound_degree_height (Module.finrank ℚ K) h : ℝ)) * ‖σ b‖

def polynomial_height_property : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 →
    number_field_height x < 1 / (skolem_dimension_bound (Module.finrank ℚ K) : ℝ) → ∃ m : ℕ, 0 < m ∧ x ^ m = 1

def field_polynomial_bound_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (y : K), y ≠ 0 →
    2 * (Module.finrank ℚ K : ℝ) * number_field_height y =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)| + ∑ᶠ v : FinitePlace K, |Real.log (v y)|

def num_105 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      number_field_height (∑ i ∈ S, x i) ≤ ∑ i ∈ S, number_field_height (x i) + S.card * Real.log 2) ∧
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      number_field_height (∏ i ∈ S, x i) ≤ ∑ i ∈ S, number_field_height (x i)) ∧
    (∀ x : K, 0 ≤ number_field_height x) ∧
    (∀ z : ℤ, number_field_height (z : K) ≤ Real.log (|(z : ℝ)| + 1)) ∧
    (∀ (τ : K →+* K) (x : K), number_field_height (τ x) = number_field_height x) ∧
    ∀ (σ : K →+* ℂ) (x : K), ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * number_field_height x)

def polynomial_bound_over_number_fields : Prop :=
  ∀ (n : ℕ) (ν : Fin n → ℂ), all_coordinates_norm_one ν → ∀ (r β : ℕ) (b : Fin r → Fin n → ℤ),
    (∀ i j, |b i j| ≤ β) →
    (∀ c : Fin n → ℤ, laurent_monomial ν c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)) →
    ∃ (s : ℕ) (B : Fin n → Fin s → ℤ) (y : Fin s → ℂ), s ≤ n ∧ all_coordinates_norm_one y ∧
      (∀ j i, |B j i| ≤ skolem_positivity_bound_of_n_beta n β) ∧ (∀ j, ν j = laurent_monomial y (B j)) ∧
      ∀ x : Fin s → ℂ, all_coordinates_norm_one x → ∀ c : Fin n → ℤ, laurent_monomial ν c = 1 →
        laurent_monomial (fun j => laurent_monomial x (B j)) c = 1

def number_field_polynomial_condition_3 : Prop :=
  ∀ (n : ℕ) (ν z : Fin n → ℂ), all_coordinates_norm_one ν → all_coordinates_norm_one z →
    (∀ c : Fin n → ℤ, laurent_monomial ν c = 1 → laurent_monomial z c = 1) →
    ∀ k κ : ℕ, 0 < k → 0 < κ →
    (∀ c : Fin n → ℤ, (∀ j, |c j| ≤ positivity_index_bound_1 n k) → laurent_monomial ν c ≠ 1 →
      1 / (κ : ℝ) ≤ ‖laurent_monomial ν c - 1‖) →
    ∀ N₀ : ℕ, ∃ q : ℕ, N₀ ≤ q ∧ q < N₀ + positivity_index_bound_2 n k κ ∧
      ∀ j, ‖ν j ^ q - z j‖ < 1 / (k : ℝ)

def laurent_minimum_critical_point_condition : Prop :=
  ∀ (s m : ℕ) (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ),
    (∀ x, all_coordinates_norm_one x → (laurent_polynomial_eval c e x).im = 0) → ∀ (D : ℕ) (t : ℝ), 0 < t →
    ∃ x : Fin s → ℂ, all_coordinates_norm_one x ∧
      (∀ y, all_coordinates_norm_one y → (laurent_polynomial_eval c e x).re + t * complex_vector_weight D x ≤
        (laurent_polynomial_eval c e y).re + t * complex_vector_weight D y) ∧
      ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
        -(1 / (t * D)) * ∑ i, (e i j : ℂ) * c i * laurent_monomial x (e i)

def nonzero_root_norm_lower_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (p : Polynomial K) (h : ℕ), p ≠ 0 →
    (∀ i, number_field_height (p.coeff i) ≤ h) → ∀ y : ℂ, y ≠ 0 → (p.map σ).eval y = 0 →
    1 / (((p.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h)) ≤ ‖y‖

end w_arith.Roth_1.Subspace_1
