import P.AuxiliaryPolynomialRelations_M09725
import P.PoleBoundData_M70210

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.translated_modular_norm w_arith.ridout_form_condition

def seven_constraint_index (r : ℕ) : ridout_form_condition.SevenIndexConstraint r → polynomial_parameter_space_1 r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr

def parameter_index_sequence (r : ℕ) : ℕ → polynomial_parameter_space_1 r
  | 0 => .inl 7
  | _ + 1 => .inl 0

def polynomial_stage_bound_1 (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => number_field_size_bound_1 s l m
  | _ + 1 => geometric_stage_bound 1 q s l m κ 1

def prime_polynomial_atlas {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)

def exists_power_mem_weighted_poly_filtration : Prop :=
  ∀ q s l m κ r k : ℕ, arithmetic_parameter_condition q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l →
      theta_table_size 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : witt_vector_ring p) (θ : Fin q → witt_vector_ring p) (s₀ n₀ M : witt_vector_ring p),
        IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
      ∀ τ : polynomial_parameter_space_1 r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, disjoint_average_norm_dist_bounds p (fun _ : polynomial_parameter_space_1 r => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (.inl 0) ^ E) ∈
        weighted_poly_filtration p (m + 1) k (witt_lift_of_bivariate_polynomial r (arithmetic_growth_bound q m) (prime_polynomial_atlas g₀ θ) s₀ n₀ M) (parameter_index_sequence r)
          (polynomial_stage_bound_1 q s l m κ) τ (recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r)) 2

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
