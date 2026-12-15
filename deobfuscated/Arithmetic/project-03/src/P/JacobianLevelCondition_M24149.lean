module
public import P.WeightedCoeff_M03981

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def JacobianSystem.jacobian_level_condition {ι : Type} [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ (∀ i, (V.eqn i).totalDegree ≤ s ∧ ∀ a, |(V.eqn i).coeff a| ≤ s) ∧
    V.Δ.totalDegree ≤ s ∧ ∀ a, |V.Δ.coeff a| ≤ s

def polynomial_system_size_condition {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ Fintype.card κ ≤ s ∧ ∀ j, (ρ j).totalDegree ≤ s ∧ ∀ a, |(ρ j).coeff a| ≤ s

def uniform_polynomial_parameter_bound (T C p₀ : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (s : ℕ), V.tuple_scalar_condition →
    V.jacobian_level_condition s → ∀ (p : ℕ) [Fact p.Prime], p₀ s < p →
    ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C s) ∧
        map (Int.castRingHom K) V.Δ ^ T s * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def polynomial_uniformity_hypothesis : Prop :=
  ∃ T C p₀ : ℕ → ℕ, Computable T ∧ Computable C ∧ Computable p₀ ∧
    uniform_polynomial_parameter_bound T C p₀

def polynomial_size_condition_12 (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    polynomial_system_size_condition ρ s →
    ∃ (V : Fin (m s) → JacobianSystem ι), (∀ t, (V t).tuple_scalar_condition ∧ (V t).jacobian_level_condition (s' s)) ∧
      (∀ t j, (V t).Δ * ρ j ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval x ((V t).eqn i) = 0) ∧ aeval x (V t).Δ ≠ 0

def polynomial_index_condition : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ polynomial_size_condition_12 m s'

def bivariate_parameter_bound (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (s k : ℕ), V.tuple_scalar_condition →
    V.jacobian_level_condition s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2), A ∈ weight_filtration_1 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S), V.DifferentialGenericPoint x →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weight_filtration_1 p _ _ 1 (k₁ s k)) ∧
        V.quadratic_polynomial_atlas p ^ T s k * A = ∑ i, ∑ j, B i j * (V.witt_constraint_polynomials p i).coeff j

def polynomial_bound_hypothesis_3 : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    bivariate_parameter_bound T k₁ p₀

def polynomial_index_bound_1 : Prop := polynomial_uniformity_hypothesis → polynomial_bound_hypothesis_3

end w_arith.AbelianHeights_1
