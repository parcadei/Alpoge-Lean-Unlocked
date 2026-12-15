module
public import P.AffineRelationSystem_M56484
public import P.Data_M97282

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

abbrev not_independent_of_single_generator : Fin 2 → ℕ := fun _ => 2

def real_exponent_pair (a b : ℕ) : Fin 2 → ℝ := ![(a : ℝ), (b : ℝ)]

def witt_polynomial_lift_3 (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) not_independent_of_single_generator) :=
  aeval (exists_universal_support_polynomial p not_independent_of_single_generator (PrimeLocalAnalysis.padic_matrix_set_transform p)) Φ

def multivariate_degree_condition_29 : Prop :=
  ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), Data_1 a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ derivation_finset_prod D ≤ 8 * δ * (Real.log (max 1 (CompatibleTorsionAction Φ)) + δ) ∧
  ∀ ν : ℕ, 1 ≤ ν → ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → (δ + ν + 2) ^ 5 < p →
  ∀ x : Fin 2 → ℤ, ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) not_independent_of_single_generator) (e : ℝ),
    e ≤ Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1 ∧
    Q ∈ weight_filtration_1 p not_independent_of_single_generator (PrimeLocalAnalysis.padic_matrix_set_transform p) (real_exponent_pair a b) e ∧
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) not_independent_of_single_generator (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) x) Q ≠ 0 ∧
    ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) not_independent_of_single_generator), K ≤ (δ + ν + 2) ^ 3 ∧
      (∀ j, A j ∈ weight_filtration_1 p not_independent_of_single_generator (PrimeLocalAnalysis.padic_matrix_set_transform p) (real_exponent_pair a b) (e + real_exponent_pair a b i * K - δ * ν)) ∧
      disjoint_average_norm_dist_bounds p not_independent_of_single_generator (PrimeLocalAnalysis.padic_matrix_set_transform p) (X i) ^ K * Q = ∑ j ∈ Finset.range (ν + 1),
        (witt_polynomial_lift_3 p Φ).coeff 0 ^ (p * (ν - j)) * (witt_polynomial_lift_3 p Φ).coeff 1 ^ j * A j

end w_arith.Roth_1
