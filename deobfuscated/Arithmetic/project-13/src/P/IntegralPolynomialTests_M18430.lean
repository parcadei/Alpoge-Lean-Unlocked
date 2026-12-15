import P.TotalDegreeConstAndCoeffLe_M28530
import P.EtaleSolutionCombinedBound_M98778

namespace w_arith.MultivariatePolynomialCoefficients

def polynomial_rank_bound (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

def four_parameter_polynomial_complexity_bound (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

def quadratic_input_rank_bound (s m l : ℕ) : ℕ := polynomial_rank_bound 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))

def polynomial_complexity_bound_9 (l : ℕ) : ℕ := quadratic_input_rank_bound (E.ValuationOperatorBounds.isa_101 + 2) (E.ValuationOperatorBounds.level_bound l) l

end w_arith.MultivariatePolynomialCoefficients

open MvPolynomial
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

def polynomial_condition_at_degree (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], four_parameter_polynomial_complexity_bound d n M < p →
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : Pol_101 K (exponent_vector d n)), 0 < θ → Q ∈ weight_filtration_1 p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ four_parameter_polynomial_complexity_bound d n M) →
        Q ∈ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 θ) → Q = 0

def bounded_period_expansion (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : Pol_101 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ weight_filtration_1 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval z (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ'

def prime_field_polynomial_condition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : Pol_101 K (exponent_vector r (m + 1))) (γ : ℝ), 1 ≤ N → polynomial_rank_bound r m N < p → Q ≠ 0 →
      Q ∈ weighted_polynomial_subspace p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ polynomial_rank_bound r m N ∧
      disjoint_average_norm_dist_bounds p _ K h ∈ polynomial_threshold_ideal p (2 * (r * m) + 1 + r) Q

def IntegralPolynomialTests : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], prime_field_polynomial_condition p K

def polynomial_reconstruction_bound_1 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ joint_weight_filtration p K m r l (8 * (m + 1) ^ 2 : ℕ) s

def polynomial_generator_condition_2 : Prop := ∀ s m l : ℕ, 0 < s → polynomial_reconstruction_bound_1 s m l →
    translated_modular_norm.polynomial_list_bound (s + 1) l m (quadratic_input_rank_bound s m l)

end w_arith.MultivariatePolynomialCoefficients
