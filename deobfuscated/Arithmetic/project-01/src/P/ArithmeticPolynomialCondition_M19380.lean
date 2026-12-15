module
public import P.Positivity_M36938

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.lifted_complexity_bound
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module

def weighted_cubic_eval_log_height_bound : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι κ : Type) [Fintype ι] [Fintype κ]
  (s m : ℕ) (ζ : K) (x : ι → K) (R : κ → MvPolynomial (Option ι) ℤ), 0 < m → ζ ^ m = 1 →
  (∀ q, Bounded_1 s (R q) ∧ (R q).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) →
  logHeight (fun q => aeval (fun o : Option ι => o.elim ζ x) (R q)) ≤ 3 * logHeight x + s * finrank ℚ K

def arithmetic_polynomial_condition_8 : Prop := ∀ (g M s : ℕ) (R : Der_100 g M → rank_condition_space g M →
    rank_condition_space g M → Der_100 g M → MvPolynomial (Option (Der_100 g M)) ℤ),
  iterated_rank_relation s R → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ E₀ : Fin g → rank_condition_space g M,
  theta_matrix_value M τ (Subtype.val ∘ E₀) ≠ 0 → ∀ (a : Der_100 g M) (κ μ : ℂ)
  (B : Matrix (Fin g) (Fin g) ℂ), κ * theta_value_at_level M τ a ≠ 0 → B.IsSymm →
  (∀ e e', ∑ c, aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M) fun b =>
      κ * theta_value_at_level M τ b) (R a e e' c) *
    (μ * (κ * theta_value_at_level M τ c) + ∑ j, ∑ k, B j k * theta_partial_derivative {j, k} M τ 0 c) = 0) → B = 0

end w_arith.AbelianHeights_1.GradedOperatorExpansion.lifted_complexity_bound
