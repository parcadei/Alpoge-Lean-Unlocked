import P.TotalDegreeConstAndCoeffLe_M28530
import Q.Count_M57844
import Q.NormKroneckerEqMul_M85062

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace w_arith.E.ValuationOperatorBounds
open Ari_102.Pri_101.PolynomialElimination_2

def weighted_sum_strict_inequality_witness (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, MultivariatePolynomial_2.paired_integrals_eq_diagonal (m := m) x (MultivariatePolynomial_2.vector_weight p) (fun a => MultivariatePolynomial_2.Mat_100.wt (MultivariatePolynomial_2.coordinate_order p i) a < l * T)
      + ∑ i : Fin n, MultivariatePolynomial_2.paired_integrals_eq_diagonal (m := m) x (MultivariatePolynomial_2.vector_weight p) (fun a => (l + c) * T < MultivariatePolynomial_2.Mat_100.wt (MultivariatePolynomial_2.coordinate_order p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, MultivariatePolynomial_2.paired_integrals_eq_diagonal (m := m) x (MultivariatePolynomial_2.prime_order p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < MultivariatePolynomial_2.Mat_100.wt (MultivariatePolynomial_2.coordinate_exponent_2 p i0) a))
    < MultivariatePolynomial_2.paired_integrals_eq_diagonal (n := n) (m := m) x (MultivariatePolynomial_2.vector_weight p) (fun _ => True)

def elimination_of_power_bounds (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, weighted_sum_strict_inequality_witness n q (b + 1 + 2 * c') (mul_pair_indexed_matrix_apply b l) l
def intermediate_field_integrality_27 : Prop := ∀ n q b c' : ℕ, elimination_of_power_bounds n q b c'

def exists_witt_auxiliary_polynomial (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, MultivariatePolynomial_2.WittAuxiliaryPolynomial B' m (l * T) ((l + c) * T) T P

def witt_auxiliary_polynomial_of_elimination : Prop := ∀ n q c m l : ℕ, weighted_sum_strict_inequality_witness n (q + 1) c m l → exists_witt_auxiliary_polynomial n q c m l

def joint_weight_filtration_nontrivial (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ joint_weight_filtration p K m r l T s

def parameter_shift_of_witt_auxiliary_polynomial : Prop := ∀ c m l : ℕ, exists_witt_auxiliary_polynomial 2 3 c m l → joint_weight_filtration_nontrivial (c + 2) m l

def homogeneous_witness_in_threshold_ideal (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : Pol_101 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weighted_polynomial_subspace p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ disjoint_average_norm_dist_bounds p dep K h ∈ polynomial_threshold_ideal p (2 * S) Q

def polynomial_action_condition_1 : Prop := ∀ S N₁ : ℕ, homogeneous_witness_in_threshold_ideal S N₁ (core_size_bound S N₁)

def auxiliary_condition_10 : Prop := ∀ s m l κ : ℕ, joint_weight_filtration_nontrivial s m l → homogeneous_witness_in_threshold_ideal (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
  translated_modular_norm.polynomial_list_bound (s + 1) l m κ

end w_arith.E.ValuationOperatorBounds
