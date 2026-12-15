module
public import P.ExistsUniformGrowthExponent_M36031

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

def witt_shift_product_teichmuller_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S),
  MonicPlaneModel n (D * witt_vector_shift n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def monomial_relation_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (AnalyticCoordinateData K n ι)),
  (∀ j < n, D.coeff j ∈ weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (witt_vector_shift n D).coeff j ∈ weight_filtration_1 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-witt_vector_shift n D).coeff j ∈ weight_filtration_1 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def relation_coeff_weight_filtration : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ) (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ j < n,
    (coordinate_witt_vector p K n (β := β) den).coeff j ∈ weight_filtration_1 p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ weight_filtration_1 p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def weighted_witt_coordinate_span_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι κ : Type) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (i : κ)
  (Z : WittVector p (AnalyticCoordinateData K n ι)) (ω : ι → ℝ) (γ : ℝ), (∀ j < n, Z.coeff j ∈ weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ witt_coordinate_span_1 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def extended_variable_coeff_mem_filtered_span : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (extended_variable_polynomial p K n den num (.inr l)).coeff j ∈
      witt_coordinate_span_1 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * weight_filtration_1 p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def witt_coeff_filtration_of_monomial_relations : Prop := monomial_relation_condition → relation_coeff_weight_filtration → weighted_witt_coordinate_span_bound → extended_variable_coeff_mem_filtered_span

def cleared_monomial_sum_vanishes : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ) (A : AnalyticCoordinateData K n (α ⊕ β)),
  0 < n → sum_coordinate_data p K n (β := β) den ≠ 0 → A ∈ weight_filtration_1 p _ K 1 b → flag_vanishing_condition p K n den num A →
  ∑ I ∈ bounded_adjoint_spans p (fun _ : α ⊕ β => n) b, D p K I A * ((coordinate_witt_vector p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - relation_term_weight_2 p I)) * ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) = 0

def monomial_vanishing_of_elimination : Prop := witt_shift_product_teichmuller_condition → cleared_monomial_sum_vanishes

def witt_operator_pull_mul : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (N : AnalyticCoordinateData K n α) (A : AnalyticCoordinateData K n (α ⊕ β)),
  exists_uniform_growth_exponent p K n den num t (pull p K n .inl N * A) = pull p K n .inl N * exists_uniform_growth_exponent p K n den num t A

def witt_operator_one_eq_den_pow : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ), 0 < n → 0 < t →
  exists_uniform_growth_exponent p K n den num t 1 = sum_coordinate_data p K n (β := β) den ^ (n * t)

def polynomial_reduction_condition_26 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : AnalyticCoordinateData K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weight_filtration_1 p _ K τ γ →
    exists_uniform_growth_exponent p K n den num t A ∈ weight_filtration_1 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def polynomial_elimination_property_6 : Prop := monomial_relation_condition → relation_coeff_weight_filtration → polynomial_reduction_condition_26

def witt_denominator_weight_filtration_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → sum_coordinate_data p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : AnalyticCoordinateData K n (α ⊕ β)), t ≤ b → A ∈ weight_filtration_1 p _ K 1 b → flag_vanishing_condition p K n den num A →
    sum_coordinate_data p K n (β := β) den ^ (n * (b - t)) * exists_uniform_growth_exponent p K n den num t A ∈
      wronskian_bounds_of_group_data p K n t b (rel p K n den num) * weight_filtration_1 p _ K 1 (b + n * c * b : ℕ)

def witt_filtration_condition_1 : Prop := cleared_monomial_sum_vanishes → extended_variable_coeff_mem_filtered_span → relation_coeff_weight_filtration → witt_denominator_weight_filtration_condition

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
