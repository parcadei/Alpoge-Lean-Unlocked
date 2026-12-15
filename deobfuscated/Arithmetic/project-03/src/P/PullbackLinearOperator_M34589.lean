module
public import P.AnalyticCoordinateData_M99312

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

def witt_vector_shift {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

def relation_term_weight_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : Mat_100 dep) : ℕ := Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) I

def bounded_adjoint_spans (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (Mat_100 dep) :=
  (finite_bounded_adjoint_span (p := p) (dep := dep) b).toFinset

def bou_104 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (Mat_100 dep) :=
  (bounded_adjoint_spans p dep t).filter fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def extend_analytic_coordinates {ζ : Type} (k : ℕ) (R : AnalyticCoordinateData K n ζ) : AnalyticCoordinateData K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((exists_universal_support_polynomial p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - relation_term_weight_2 p a)) *
    ev K _ (fun w => exists_universal_support_polynomial p (fun _ : Option ζ => n) K (some w) * witt_vector_shift n (exists_universal_support_polynomial p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def polynomial_model_submodule {ι : Type} (T : AnalyticCoordinateData K n ι →ₗ[K] AnalyticCoordinateData K n ι) (θ a : ℕ) (P : AnalyticCoordinateData K n ι) : Submodule K (AnalyticCoordinateData K n ι) :=
  Submodule.span K {x | ∃ I : Mat_100 fun _ : ι => n, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

structure PullbackLinearOperator (T : AnalyticCoordinateData K n (α ⊕ β) →ₗ[K] AnalyticCoordinateData K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = sum_coordinate_data p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weight_filtration_1 p _ K τ γ →
    T A ∈ weight_filtration_1 p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  wronskian_bounds_of_group_data : ∀ (b : ℕ) A, θ ≤ b → A ∈ weight_filtration_1 p _ K 1 b → flag_vanishing_condition p K n den num A →
    sum_coordinate_data p K n (β := β) den ^ (n * (b - θ)) * T A ∈ wronskian_bounds_of_group_data p K n θ b (rel p K n den num) * weight_filtration_1 p _ K 1 (b + n * c * b : ℕ)
end

def pullback_polynomial_size_bound (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def pullback_elimination_degree_bound (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def finite_place_index_1 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def degree_weight_bound_1 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def polynomial_degree_bound_7 (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def polynomial_degree_parameter (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def homogeneous_witness_in_threshold_ideal (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : Pol_101 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weighted_polynomial_subspace p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ disjoint_average_norm_dist_bounds p dep K h ∈ polynomial_threshold_ideal p (2 * S) Q

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
