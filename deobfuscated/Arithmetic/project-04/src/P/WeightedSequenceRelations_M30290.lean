import P.FiltrationBreakpoints_M06414

namespace w_arith.ValuedPolynomialExtensions

open IntermediateField

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K)
  (μ : ValuationSubring K → ℕ)

def valuation_level_condition (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
  (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π → ∃ u : Fin n → O,
    O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m

def adjoin_ratios_of_span (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', valuation_level_condition D μ m g ∧ valuation_level_condition D μ m g' ∧ a = g / g'}
end

def WeightedSequenceRelations (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (⊤ : IntermediateField k K).FG →
  (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) → IsTranscendenceBasis k z →
  (Matrix.of fun i j => D i (z j)) = 1 → ∀ (μ : ValuationSubring K → ℕ) (T : Finset K),
    (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) → (∃ l, Algebra.IsAlgebraic (adjoin_ratios_of_span D μ l) K) → adjoin_ratios_of_span D μ (m₀ n) = ⊤

def filtration_breakpoints_of_weighted_relations : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → WeightedSequenceRelations m₀ → FiltrationBreakpoints fun n => n * m₀ n

end w_arith.ValuedPolynomialExtensions
