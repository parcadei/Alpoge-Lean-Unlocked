module
public import P.PowFourHalfSizeSubOne_M84298

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def has_univariate_reduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (I : Mat_100 (exponent_vector 2 (m + 1))),
    P ∈ witt_family_submodule p K m θ r l T s → 2 * (m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ T → D p K I P ∈ witt_family_submodule p K m θ r l T (s + 1)

def polynomial_system_vanishing_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))), P ∈ witt_family_submodule p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : Pol_101 K (exponent_vector 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ witt_family_submodule p K m θ r l T s ∧ P₁ ∈ weighted_polynomial_subspace p _ K 1 γ

def polynomial_generator_condition_2 : Prop :=
  ∀ q s m l κ : ℕ, polynomial_reconstruction_bound_1 q s m l → binary_homogeneous_threshold_witness (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    arithmetic_parameter_condition q (s + 1) l m κ

end w_arith.ridout_form_condition.ValuationOperatorBounds
