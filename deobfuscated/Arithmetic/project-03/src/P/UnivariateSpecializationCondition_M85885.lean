module
public import P.PullbackLinearOperator_M34589
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

def univariate_specialization_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∃ F : β → MvPolynomial (α ⊕ β) (WittVector p K),
    (∀ l, (F l).totalDegree ≤ c + 1) ∧ ∀ l, rel p K n den num l = witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K) (F l)

def polynomial_model_le_weight_filtration : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (T : AnalyticCoordinateData K n (α ⊕ β) →ₗ[K] AnalyticCoordinateData K n (α ⊕ β))
  (k θ a : ℕ) (P : AnalyticCoordinateData K n (α ⊕ β)), PullbackLinearOperator p K n den num T k θ → P ∈ weight_filtration_1 p _ K 1 k →
  (∀ k' : ℕ, polynomial_degree_parameter n k θ a ≤ k' → polynomial_model_submodule p K n T θ a P ≤ weight_filtration_1 p _ K 1 k') ∧
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ weight_filtration_1 p _ K τ γ →
    polynomial_model_submodule p K n T θ a P ≤ weight_filtration_1 p _ K τ (a * γ + t₀ * ((2 * k + n * k + 1) * θ : ℕ))

def filtered_congruence_after_clearing_denominators : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (T : AnalyticCoordinateData K n (α ⊕ β) →ₗ[K] AnalyticCoordinateData K n (α ⊕ β)) (P R : AnalyticCoordinateData K n (α ⊕ β)) (u₀ : α),
  univariate_specialization_condition → GrowthDualityHypotheses → w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.polynomial_interpolation_condition → 0 < n → 0 < θ → den.totalDegree ≤ k →
  (∀ l, (num l).totalDegree ≤ k) → sum_coordinate_data p K n (β := β) den ≠ 0 → PullbackLinearOperator p K n den num T k θ →
  P ∈ weight_filtration_1 p _ K 1 k → R ∈ weight_filtration_1 p _ K 1 k → flag_vanishing_condition p K n den num (P - left_coordinate_data p K n (β := β) u₀ * R) →
  ∀ E k' : ℕ, pullback_elimination_degree_bound n k θ a ≤ E → finite_place_index_1 n k θ a + k * E ≤ k' →
  ∀ X ∈ polynomial_model_submodule p K n T θ a P, ∃ B ∈ weight_filtration_1 p _ K 1 k', left_coordinate_data p K n (β := β) u₀ ^ a * B ∈ weight_filtration_1 p _ K 1 k' ∧
    sum_coordinate_data p K n (β := β) den ^ E * (X - left_coordinate_data p K n (β := β) u₀ ^ a * B) ∈
      associated_submodule_2 p K n k' (rel p K n den num) * weight_filtration_1 p _ K 1 k'

def cleared_pull_mem_filtered_product : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ]
  (e : σ → α) (T : AnalyticCoordinateData K n (α ⊕ β) →ₗ[K] AnalyticCoordinateData K n (α ⊕ β)) (P : AnalyticCoordinateData K n (α ⊕ β)) (Q : AnalyticCoordinateData K n σ) (γ : ℝ)
  (A : AnalyticCoordinateData K n α) (j : ℕ), univariate_specialization_condition → GrowthDualityHypotheses → w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.polynomial_interpolation_condition → 0 < n → 0 < θ → Function.Injective e →
  den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) → sum_coordinate_data p K n (β := β) den ≠ 0 →
  PullbackLinearOperator p K n den num T k θ → P ∈ weight_filtration_1 p _ K 1 k → j ≤ k → Q ∈ weighted_polynomial_subspace p _ K 1 γ → γ ≤ k → A ∈ weight_filtration_1 p _ K 1 k →
  flag_vanishing_condition p K n den num (sum_coordinate_data p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P) →
  ∀ E k₁ k₂ : ℕ, degree_weight_bound_1 n k θ a ≤ E → polynomial_degree_bound_7 n k θ a + k * E ≤ k₁ → k₁ ≤ k₂ →
  ∀ I : Mat_100 fun _ : σ => n, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (θ : ℝ) - 1 →
    sum_coordinate_data p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈
      (polynomial_model_submodule p K n T θ a P ⊔ associated_submodule_2 p K n k₂ (rel p K n den num)) * weight_filtration_1 p _ K 1 k₁

def exists_homogeneous_filtered_witness : Prop := ∀ s n k θ a κ : ℕ, homogeneous_witness_in_threshold_ideal (s * (n - 1)) ((a + θ) * k) κ → ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ] [Nonempty σ]
  (e : σ → α) (M : Submodule K (AnalyticCoordinateData K n (α ⊕ β))) (E k₁ k₂ : ℕ) (Q : AnalyticCoordinateData K n σ) (γ : ℝ),
  0 < n → Fintype.card σ ≤ s → 2 * s * (n - 1) + 1 ≤ θ → Function.Injective e → polynomial_elimination_condition_8 p K n →
  Q ≠ 0 → Q ∈ weighted_polynomial_subspace p _ K 1 γ → γ ≤ k → k₁ + κ ≤ k₂ →
  (∀ I : Mat_100 fun _ : σ => n, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (θ : ℝ) - 1 →
    sum_coordinate_data p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈ M * weight_filtration_1 p _ K 1 k₁) →
  ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    sum_coordinate_data p K n (β := β) den ^ E * disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h) ∈ M * weight_filtration_1 p _ K 1 k₂

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
