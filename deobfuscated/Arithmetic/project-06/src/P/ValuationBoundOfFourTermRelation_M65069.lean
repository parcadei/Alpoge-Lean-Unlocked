import P.ExistsIntegralAdjointSeparator_M63849

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial
open w_arith.D hiding MonicPlanePolynomialData WeightedIrreducibilityBounds shifted_commutator_sandwich_eq_zero canonical_transform commutator_polynomial_prime_condition prime_polynomial_reduction_1 root_translation_condition section_polynomial_ideal_condition polynomial_ideal_condition polynomial_ideal_condition_3

theorem MonicPlanePolynomialData.degree_lt_discriminant_degree {K : Type} [Field K] {p a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (h : MonicPlanePolynomialData p a N G b c Δ) :
    N < Δ.natDegree := by
  obtain ⟨u, v, hR⟩ := h.R
  simpa using hR 1 (one_dvd _) (one_dvd _)

theorem valuation_bound_of_four_term_relation (p N : ℕ) (hN : N ≠ 0) : 2 * (N * exists_integral_adjoint_separator p N) ≤ 2 * (N * p) + p + 2 * N := by
  have h := Nat.div_mul_le_self (p + 2 * N - 1) (2 * N)
  have e : 2 * (N * exists_integral_adjoint_separator p N) = 2 * (N * p) + (p + 2 * N - 1) / (2 * N) * (2 * N) := by unfold exists_integral_adjoint_separator; ring
  omega

def prime_polynomial_degree_condition_2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' → WeightedIrreducibilityBounds p a N Δ 0 R R' →
    ∃ q' h_arg_14021 h_arg_8318 ρ : K[X][X], SubmoduleLimitModel p G b c Δ q' h_arg_14021 h_arg_8318 R R' ∧ DifferentialHeightData a (D.canonical_transform p a N : ℕ) q' ∧
      DifferentialHeightData a ((D.canonical_transform p a N : ℤ) - (a + 1) * p) h_arg_14021 ∧ DifferentialHeightData a ((D.canonical_transform p a N : ℤ) - 2 * p) h_arg_8318 ∧
      DifferentialHeightData a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ ∧ G ∣ C (Δ ^ p) * q' - (R + c * ρ) ∧
      G ∣ C (Δ ^ p) * h_arg_14021 - derivative G ^ p * ρ ∧ G ∣ C (Δ ^ p) * h_arg_8318 - (R' + det_eq_vandermonde_sum G ^ p * ρ)

end w_arith.IntegralPoints_1
