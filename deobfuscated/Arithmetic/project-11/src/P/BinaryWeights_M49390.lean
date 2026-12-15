import P.PolynomialConditionOfAuxiliaryBounds_M75506

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def binary_weights : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def bounded_weight_indices (p n : ℕ) (e : ℝ) : Set (Mat_100 (constant_pair n)) := {a | finrank_adjoin_le_card_of_galois_labels p 1 a = e}

def filtered_adjoint_span (p n : ℕ) (e ν : ℝ) : Set (Mat_100 (constant_pair n)) := {a | finrank_adjoin_le_card_of_galois_labels p 1 a = e ∧ finrank_adjoin_le_card_of_galois_labels p binary_weights a < ν}

def witt_pair_ideal_transport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n),
        Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)), Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ →
        σ Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ) ∧
      ∀ (t : ℝ) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)),
        Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 0) t →
        σ Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) t

def adjoint_approximation_count_lt_weight_count : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * ridout_bound n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (filtered_adjoint_span p n e ν).ncard < (bounded_weight_indices p n e).ncard

end ExplicitBounds_1.PolynomialGrowthBounds
