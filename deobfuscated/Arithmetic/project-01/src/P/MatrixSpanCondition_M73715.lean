module
public import P.GrowthDualityHypotheses_M86291

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.evaluation_condition_of_lift

open Matrix

def matrix_submodule_condition_17 : Prop := ∀ (E κ F : Type) [Field F] (k : ℕ) (N : E → κ → F) (col : Fin k → κ),
  independent_columns N col → ∃ I₀ : Fin k → E, factorial_smul_alternating_expansion N col I₀ ≠ 0 ∧
    ∃ c : E → Fin k → F, ∀ e q, N e q = ∑ i, c e i * N (I₀ i) q

def matrix_submodule_condition_36 : Prop := ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  (U : Set V) (m : ℕ), Module.finrank F V ≤ m → (0 : V) ∈ U → (∀ (c : F) (u : V), u ∈ U → c • u ∈ U) →
    ∀ w ∈ Submodule.span F U, ∃ u : Fin m → V, (∀ j, u j ∈ U) ∧ ∑ j, u j = w

def is_matrix_stable : Prop := ∀ (F τ : Type) [Field F] [Fintype τ] [DecidableEq τ] (g k : ℕ)
  (B : τ → Matrix (Fin g) (Fin g) F) (h : Fin k → Fin g → F) (t₀ : τ),
  Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) = ⊤ →
  ∀ t, (Matrix.of fun i i' => h i ⬝ᵥ B t *ᵥ h i') ∈ Submodule.span F (Set.range
    fun X : τ → (Fin g → F) × (Fin g → F) => Matrix.of fun i i' =>
      (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ h i' else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det)

def matrix_span_condition : Prop := ∀ (F τ : Type) [Field F] [Fintype τ] [DecidableEq τ] (g k : ℕ)
  (B : τ → Matrix (Fin g) (Fin g) F) (h : Fin k → Fin g → F) (t₀ t₁ : τ), t₀ ≠ t₁ → (∀ t, (B t).IsSymm) →
  Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) = ⊤ →
  ∀ (t t' : τ) (C : Matrix (Fin k) (Fin k) F),
    (Matrix.of fun i i' => h i ⬝ᵥ B t *ᵥ h i') * C * (Matrix.of fun i i' => h i ⬝ᵥ B t' *ᵥ h i') -
      (Matrix.of fun i i' => h i ⬝ᵥ B t' *ᵥ h i') * C * (Matrix.of fun i i' => h i ⬝ᵥ B t *ᵥ h i') ∈
    Submodule.span F (Set.range fun X : τ → (Fin g → F) × (Fin g → F) => Matrix.of fun i i' =>
      (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ (X t).2 else if t = t₁ then h i' ⬝ᵥ B s *ᵥ (X t).2
        else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det)

end w_arith.AbelianHeights_1.GradedOperatorExpansion.evaluation_condition_of_lift
