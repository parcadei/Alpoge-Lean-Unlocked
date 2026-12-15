module
public import P.JacobianLevelCondition_M24149
public import P.SeparatingIntegralElement_M44104
public import P.EtaleSolutionCombinedBound_M98778

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

def uniform_weighted_nonvanishing (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (N k T k₁ : ℕ),
    V.jacobian_level_condition N → k ≤ N → T ≤ N → k₁ ≤ N → ∀ a : ℕ, 0 < a →
    ∀ (p : ℕ) [Fact p.Prime], max (p₀ N) (k' N a) < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)),
        P ∈ weight_filtration_1 p _ _ 1 k → R ∈ weight_filtration_1 p _ _ 1 k → P ∈ weight_filtration_1 p _ _ τ γ → (∀ i j, B i j ∈ weight_filtration_1 p _ _ 1 k₁) →
        V.quadratic_polynomial_atlas p ^ T * (P - disjoint_average_norm_dist_bounds p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.witt_constraint_polynomials p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P ≠ 0 →
        ∃ P' ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 (k' N a) (V.witt_constraint_polynomials p) τ (fun _ => a * γ + C₀ N)
            (fun _ (_ : Unit) => disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ^ a) 1,
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P' ≠ 0

def computable_uniform_polynomial_parameters : Prop :=
  ∃ (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ), Computable C₀ ∧ Computable p₀ ∧ Computable₂ k' ∧
    uniform_weighted_nonvanishing C₀ p₀ k'

def jacobian_system_coordinate_bound (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (N k n : ℕ), V.SeparatingIntegralElement →
    V.jacobian_level_condition N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, derivation_finset_prod (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → derivation_finset_prod M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
          P ∈ weight_filtration_1 p _ _ 1 k ∧ R ∈ weight_filtration_1 p _ _ 1 k ∧ P ∈ weight_filtration_1 p _ _ τ γ ∧
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S), V.DifferentialGenericPoint x →
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x P = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X u) * R)) →
      derivation_finset_prod (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def computable_polynomial_index_bound_exists : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ jacobian_system_coordinate_bound J₀

def polynomial_germ_condition_1 : Prop :=
  ∀ B : ℕ → ℕ, Computable B → polynomial_bound_condition B → exists_computable_polynomial_parameters → computable_uniform_polynomial_parameters →
    computable_polynomial_index_bound_exists

end w_arith.AbelianHeights_1
