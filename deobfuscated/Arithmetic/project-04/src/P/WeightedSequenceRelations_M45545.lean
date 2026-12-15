import P.SeparatingFormFamily_M91941

set_option autoImplicit false
namespace UniformPoints_1.ValuedFieldPolynomials_2
open IntermediateField GT
section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K) (μ : ValuationSubring K → ℕ)
def valuation_level_condition (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π →
  ∃ u : Fin n → O, O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m
def adjoin_ratios_of_span (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', valuation_level_condition D μ m g ∧ valuation_level_condition D μ m g' ∧ a = g / g'}
end
def uniform_derivation_property (p : ∀ (n : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K], (Fin n → Derivation k K K) → Prop) : Prop :=
  ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
    (⊤ : IntermediateField k K).FG → UniformBounds_1.GeometricReductionHypotheses k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → p n k K D
def WeightedSequenceRelations : Prop := uniform_derivation_property fun n _ K _ _ _ D => ∀ (μ : ValuationSubring K → ℕ) (T : Finset K), (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) →
  (∃ l, Algebra.IsAlgebraic (adjoin_ratios_of_span D μ l) K) → ∀ m ≥ 2 ^ 2 ^ (n + 12), adjoin_ratios_of_span D μ m = ⊤
def weighted_sequence_valuation_extension_condition : Prop := uniform_derivation_property fun n k K _ _ _ D => GeneralType_1 k K → ∀ m ≥ 2 ^ 2 ^ (n + 12), adjoin k {a | ∃ g g', Regular_1 D m g ∧ Regular_1 D m g' ∧ a = g / g'} = ⊤
def dedekind_arithmetic_condition_2 : Prop := uniform_derivation_property fun n k K _ _ _ D => IsAlgClosed k → GeneralType_1 k K → ∀ v : ℝ,
  (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | Regular_1 D j g}) : ℝ) ≤ v * j ^ n) → Finite (K ≃ₐ[k] K) ∧ (Nat.card (K ≃ₐ[k] K) : ℝ) ≤ 2 ^ (n * 2 ^ (n + 13)) * v
end UniformPoints_1.ValuedFieldPolynomials_2
