import P.ColumnMinorPolynomial_M86354
import P.MatrixWittCoordinates_M78864

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith
open scoped ENNReal

def adjoint_component_weight (p : ℕ) {m : ℕ} (α : Fin (m + 1) → ℕ) : ℕ := ∑ j : Fin (m + 1), p ^ (j : ℕ) * α j

def ennreal_weight_bound (p m : ℕ) (θ c : ℝ) : ℝ≥0∞ :=
  ∑' α : Fin (m + 1) → ℕ, ENNReal.ofReal (Real.exp (-(c * adjoint_component_weight p α / (θ * p ^ m))))

def weighted_monic_polynomial_condition : Prop := ∀ (p m : ℕ) (θ c : ℝ), 2 ≤ p → 0 < θ → 0 < c → ennreal_weight_bound p m θ 1 ≠ 0 ∧
    ennreal_weight_bound p m θ 1 ≠ ⊤ ∧
  ennreal_weight_bound p m θ c ≤ ENNReal.ofReal (Real.exp (2 * c / θ) / c ^ (m + 1)) * ennreal_weight_bound p m θ 1

def witt_presentation_condition : Prop := ∀ (p N q b X m : ℕ) (θ : ℝ), 2 ≤ p → 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
    16 ≤ X →
  m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ → ∃ S : ℕ, (S : ℝ) ≤
      N * (m + 1) * (1 + 2 / X) * θ * p ^ m ∧
    q * ∑ i : Fin N, Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S ∧
        (adjoint_component_weight p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} <
      Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S}

def exists_weighted_witt_auxiliary_polynomial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q b X m : ℕ) (θ : ℝ)
    (ChainMatrixConditions : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)), 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
             16 ≤ X →
    m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ →
    ∃ (P₀ : Pol_101 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧
        P₀ ∈ weighted_polynomial_subspace p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (m + 1) * (1 + 2 / X) * θ ∧ ∀ f i,
          ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K m N (ChainMatrixConditions f)) P₀ ∈
        weighted_polynomial_submodule_1 p (fun _ : Fin N => m + 1) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) ((m + 1) * (1 - 1 / X) * θ)

def prime_independence_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
      (N m r c : ℕ)
    (u : Fin N → ι) (W : WittCoordinateLift p (Fin N) (Pol_101 K fun _ : ι => m + 1)) (Q : Pol_101 K fun _ : Fin N => m + 1)
    (γ : ℝ), m ≤ r →
    (∀ k, ∀ l < m + 1, (W k).coeff l ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) →
    Q ∈ weight_filtration_1 p (fun _ : Fin N => m + 1) K 1 γ →
        (∀ k, Q ∈ weighted_polynomial_submodule_1 p (fun _ : Fin N => m + 1) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {k}) c) →
    ∃ Q' ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 ((r + 1) * γ),
      ev K (fun _ : Fin N => m + 1) (fun k => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (u k) ^ r * W k) Q =
        (∏ k, disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X (u k)) ^ ((r - m) * c)) * Q'

def _root_.ExplicitBounds_1.EffectiveSubspace_1.pairing_degree_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r →
      ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p
        (u.coeff 0) ^ (r - m) * witt_vector_transform_1 p r m u).coeff j

def polynomial_circuit_condition : Prop := pairing_degree_condition → prime_independence_condition_1
def witt_presentation_condition_1 : Prop := weighted_monic_polynomial_condition → witt_presentation_condition
def witt_relation_condition_1 : Prop := witt_presentation_condition → exists_weighted_witt_auxiliary_polynomial

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
