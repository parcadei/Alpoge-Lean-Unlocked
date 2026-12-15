module
public import P.JacobianLevelCondition_M24149

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace JacobianSystem

variable {ι : Type} [DecidableEq ι] (V : JacobianSystem ι)

structure DependentDegree where
  tower_1 : ι
  mem_of_tower_constants : tower_1 ∈ V.dependent
  degree : ℕ
  degree_pos : 0 < degree
  leading : MvPolynomial ι ℤ
  remainder : MvPolynomial ι ℤ
  polynomial_identity_2 : V.eqn ⟨tower_1, mem_of_tower_constants⟩ = leading * X tower_1 ^ degree + remainder
  coefficient_identity_2 : remainder.degreeOf tower_1 < degree
  evaluation_identity : ∀ v ∈ (V.eqn ⟨tower_1, mem_of_tower_constants⟩).vars, v ∉ V.dependent ∨ v = tower_1
  polynomial_identity : ∀ v ∈ leading.vars, v ∉ V.dependent
  denominator : MvPolynomial ι ℤ
  coefficient_identity : ∀ v ∈ denominator.vars, v ∉ V.dependent
  exists_cleared_numerator : ι → MvPolynomial ι ℤ
  substitution_identity_1 : ∀ x ∈ V.dependent, x ≠ tower_1 → ∀ v ∈ (exists_cleared_numerator x).vars,
    v ∉ V.dependent ∨ v = tower_1
  polynomial_identity_7 : ∀ x : V.dependent, (x : ι) ≠ tower_1 →
    V.eqn x = denominator * X (x : ι) - exists_cleared_numerator x
  discriminant : MvPolynomial ι ℤ
  polynomial_map_condition : ∀ v ∈ discriminant.vars, v ∉ V.dependent
  integer_coefficient_1 : MvPolynomial ι ℤ
  integer_coefficient_2 : MvPolynomial ι ℤ
  exists_integer_of_power_basis_exists_root : integer_coefficient_1 * V.eqn ⟨tower_1, mem_of_tower_constants⟩ +
    integer_coefficient_2 * pderiv tower_1 (V.eqn ⟨tower_1, mem_of_tower_constants⟩) = discriminant
  map_dvd_left : leading ∣ V.Δ
  map_dvd_right : denominator ∣ V.Δ
  map_dvd_map_1 : discriminant ∣ V.Δ

def SeparatingIntegralElement : Prop := Nonempty V.DependentDegree

end JacobianSystem

def scale_bound_1 (s : ℕ) : ℕ := (s + 2) ^ 2

def polynomial_degree_scale (s : ℕ) : ℕ := 8 * (s + 2) ^ 3

def polynomial_growth_condition_10 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (s : ℕ), V.SeparatingIntegralElement →
    V.jacobian_level_condition s → ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def polynomial_relation_14 : Prop :=
  ∃ T C : ℕ → ℕ, Computable T ∧ Computable C ∧ polynomial_growth_condition_10 T C

def polynomial_size_cutoff_1 (s : ℕ) : ℕ := 2 * (s + 1) ^ 4

def separating_element_degree_bound (s k : ℕ) : ℕ := k * (polynomial_size_cutoff_1 s + s + 1)

def polynomial_variable_bound (s k : ℕ) : ℕ :=
  k + (polynomial_size_cutoff_1 s + s + 1 + separating_element_degree_bound s k + k) * k + k * s

def iterated_degree_bound_of_nat_map (T : ℕ → ℕ) (s k : ℕ) : ℕ := k + T s * (separating_element_degree_bound s k + 1)

def two_function_iteration_bound (T C : ℕ → ℕ) (s k : ℕ) : ℕ :=
  k + polynomial_variable_bound s k + s + (separating_element_degree_bound s k + 1) * (s * T s + C s)

def polynomial_parameter_bounds (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (s k : ℕ), V.SeparatingIntegralElement →
    V.jacobian_level_condition s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2), A ∈ weight_filtration_1 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S), V.DifferentialGenericPoint x →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weight_filtration_1 p _ _ 1 (k₁ s k)) ∧
        V.quadratic_polynomial_atlas p ^ T s k * A = ∑ i, ∑ j, B i j * (V.witt_constraint_polynomials p i).coeff j

def exists_computable_polynomial_parameters : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    polynomial_parameter_bounds T k₁ p₀

end w_arith.AbelianHeights_1
