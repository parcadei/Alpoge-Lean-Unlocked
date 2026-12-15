import P.AffineRelationSystem_M56484
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def matrix_witt_coordinates (m N : ℕ) (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K)) :
    WittCoordinateLift p (Fin N) (Pol_101 K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* Pol_101 K fun _ : Fin N => m + 1) (ChainMatrixConditions i j) * exists_universal_support_polynomial p (fun _ :
      Fin N => m + 1) K j

def witt_monomial_lift (m N : ℕ) (e : Fin N → ℕ) : WittCoordinateLift p (Fin N) (Pol_101 K fun _ : Fin (N + 1) => m + 1) :=
  fun i => exists_universal_support_polynomial p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * exists_universal_support_polynomial p (fun _ : Fin (N + 1) => m +
      1) K i.succ

def weighted_atlas_submodule (m N : ℕ) (s : ℝ) : Submodule K (Pol_101 K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}
end

def polynomial_relation_condition_128 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (ChainMatrixConditions : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) *
        N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : Pol_101 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ weighted_polynomial_subspace p (fun _ : Fin N => m +
        1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K m N (ChainMatrixConditions f)) P₀ ∈
        weighted_polynomial_submodule_1 p (fun _ : Fin N => m + 1) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        ev K (fun _ : Fin N => m + 1) (witt_monomial_lift p K m N e) (ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates
            p K m N (ChainMatrixConditions f)) P₀) ∈
          weighted_atlas_submodule p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)

def weighted_atlas_submodule_membership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (ChainMatrixConditions : Matrix (Fin N)
      (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : Pol_101 K fun _ : Fin N => m + 1) (σ : ℝ), ChainMatrixConditions.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    ev K (fun _ : Fin N => m + 1) (witt_monomial_lift p K m N e) (ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K
        m N ChainMatrixConditions) P) ∈
      weighted_atlas_submodule p K m N σ →
    ∀ I : Mat_100 fun _ : Fin N => m + 1, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c →
      ev K (fun _ : Fin N => m + 1) (witt_monomial_lift p K m N e)
          (ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K m N ChainMatrixConditions) (D p K I P)) ∈
        weighted_atlas_submodule p K m N (σ - (m + 1) * (r₁ + 1) * c)

def witt_matrix_weight_bound_after_derivation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (ChainMatrixConditions : Matrix (Fin N) (Fin N)
      (WittVector p K))
    (P : Pol_101 K fun _ : Fin N => m + 1) (δ c : ℝ), ChainMatrixConditions.det.coeff 0 ≠ 0 →
    (∀ j, ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K m N ChainMatrixConditions) P ∈ weighted_polynomial_submodule_1 p (fun _ : Fin N => m + 1) K
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) δ) →
    ∀ I : Mat_100 fun _ : Fin N => m + 1, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c → ∀ j,
      ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K m N ChainMatrixConditions) (D p K I P) ∈
        weighted_polynomial_submodule_1 p (fun _ : Fin N => m + 1) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) (δ - c)

end ExplicitBounds_1.EffectiveSubspace_1
