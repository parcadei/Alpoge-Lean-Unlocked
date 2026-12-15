module
public import P.ExistsAlgClosedValuationExtension_M66040
public import Q.LinearFactorPowDvdOfWeightGap_M32042
public import P.DisjointAverageNormDistBounds_M58801

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def parameter_matrix_2 {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]

def polynomial_degree_parameters (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, MultivariatePolynomial_2.WittAuxiliaryPolynomial B' m (l * T) ((l + c) * T) T P

def polynomial_reconstruction_bound_1 (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ witt_family_submodule p K m θ r l T s

def binary_homogeneous_threshold_witness (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : Pol_101 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weighted_polynomial_subspace p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ disjoint_average_norm_dist_bounds p dep K h ∈ polynomial_threshold_ideal p (2 * S) Q

def add_four (q : ℕ) : ℕ := q + 4

def polynomial_degree_growth_bound_1 (q : ℕ) : ℕ := 3 * q + 16

def polynomial_size_bound_8 (q : ℕ) : ℕ := add_four q + 1 + 2 * polynomial_degree_growth_bound_1 q

def polynomial_size_bound_add_three (q : ℕ) : ℕ := polynomial_size_bound_8 q + 3

def pow_four_half_size_sub_one (q l : ℕ) : ℕ := 4 ^ ((l + add_four q + 1) / 2) - 1

def polynomial_complexity_bound_9 (q l : ℕ) : ℕ :=
  (fun N : ℕ => (N + 1) * N)^[2 * pow_four_half_size_sub_one q l] (2 * (8 * (pow_four_half_size_sub_one q l + 1) ^ 2 * (l + (polynomial_size_bound_8 q + 2))))

end w_arith.ridout_form_condition.ValuationOperatorBounds
