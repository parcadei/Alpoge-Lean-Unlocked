module
public import P.FiniteFamilyBoundOfListBound_M74175

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

structure JacobianSystem (ι : Type) [DecidableEq ι] where
  dependent : Finset ι
  eqn : dependent → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  mul_right_compatibility : (Matrix.of fun i j : dependent => pderiv (j : ι) (eqn i)).det ∣ Δ

namespace JacobianSystem

variable {ι : Type} [DecidableEq ι] (V : JacobianSystem ι)

def DifferentialGenericPoint {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : WittCoordinateLift p ι S) : Prop :=
  (∀ i, aeval x (V.eqn i) = 0) ∧ IsUnit ((aeval x V.Δ).coeff 0)

def witt_constraint_polynomials (p : ℕ) [Fact p.Prime] : WittCoordinateLift p V.dependent (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => 2) :=
  fun i => aeval (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (V.eqn i)

def quadratic_polynomial_atlas (p : ℕ) [Fact p.Prime] : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => 2 :=
  disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) V.Δ)

end JacobianSystem

def bounded_degree_equation_expansion : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι), ∃ T C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        map (Int.castRingHom K) V.Δ ^ T * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def bounded_weight_coefficient_expansion : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (k : ℕ), ∃ T k₁ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
      A ∈ weight_filtration_1 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S), V.DifferentialGenericPoint x →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weight_filtration_1 p _ _ 1 k₁) ∧
        V.quadratic_polynomial_atlas p ^ T * A = ∑ i, ∑ j, B i j * (V.witt_constraint_polynomials p i).coeff j

def polynomial_family_condition_32 : Prop := bounded_degree_equation_expansion → bounded_weight_coefficient_expansion

def monomial_transform_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (k T k₁ : ℕ),
    ∃ (C₀ : ℝ) (p₀ : ℕ), ∀ a : ℕ, 0 < a → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], max p₀ k' < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)),
        P ∈ weight_filtration_1 p _ _ 1 k → R ∈ weight_filtration_1 p _ _ 1 k → P ∈ weight_filtration_1 p _ _ τ γ → (∀ i j, B i j ∈ weight_filtration_1 p _ _ 1 k₁) →
        V.quadratic_polynomial_atlas p ^ T * (P - disjoint_average_norm_dist_bounds p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.witt_constraint_polynomials p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P ≠ 0 →
        ∃ P' ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 k' (V.witt_constraint_polynomials p) τ (fun _ => a * γ + C₀)
            (fun _ (_ : Unit) => disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ^ a) 1,
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P' ≠ 0

def padic_derivation_product_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (k : ℕ), 0 < k →
    ∀ η : ℝ, 0 < η → ∃ J₀ : ℝ, ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → (∀ l, derivation_finset_prod (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → derivation_finset_prod M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
          P ∈ weight_filtration_1 p _ _ 1 k ∧ R ∈ weight_filtration_1 p _ _ 1 k ∧ P ∈ weight_filtration_1 p _ _ τ γ ∧
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S), V.DifferentialGenericPoint x →
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x P = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X u) * R)) →
      derivation_finset_prod (z u) ≤ (γ + η) * J

def polynomial_block_condition : Prop :=
  w_arith.exists_symplectic_action_with_shift.Core.finite_family_finiteness_condition → bounded_weight_coefficient_expansion → monomial_transform_condition → padic_derivation_product_bound

end w_arith.AbelianHeights_1
