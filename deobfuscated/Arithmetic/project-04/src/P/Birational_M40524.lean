import P.FiltrationBreakpoints_M92743

namespace w_arith.ProjectiveHeights_1

open IntermediateField

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def derivation_order_condition_2 {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def polynomial_field_space : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ derivation_order_condition_2 D m g ∧ ∀ i, derivation_order_condition_2 D m (g * z i)

def Birational_1 (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) →
    polynomial_field_space k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
      adjoin k {a | ∃ g g', derivation_order_condition_2 D (m₀ n) g ∧ derivation_order_condition_2 D (m₀ n) g' ∧ a = g / g'} = ⊤

def filtration_breakpoints_of_weighted_relations : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → Birational_1 m₀ → FiltrationBreakpoints fun n => n * m₀ n

end w_arith.ProjectiveHeights_1
