import P.PlaceSelectionHeightInequality_M69512

noncomputable section
namespace w_arith.Variants_1.number_field_valuation_comparison_condition_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm w_arith.AllDegreesForm_1
  w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.is_adapted_family (weighted_witt_fraction_bound)

def homogeneous_family_condition_1 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (witt_vector_ring p)) (num : β → MvPolynomial α (witt_vector_ring p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : parameter_index_type α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → weighted_witt_fraction_bound p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x : parameter_index_type α β μ → witt_vector_ring p,
      witt_polynomial_weight_condition p n 3 k' x (auxiliary_relation_polynomial den num e E mon) (distinguished_sum_index u) (capped_power a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def homogeneous_family_of_growth_duality : Prop := GrowthDualityHypotheses → homogeneous_family_condition_1

end w_arith.Variants_1.number_field_valuation_comparison_condition_1
