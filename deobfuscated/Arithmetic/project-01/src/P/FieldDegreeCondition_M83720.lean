import P.WittCoordinateLift_M77920
import P.Core_M20675

namespace NumberFieldEmbeddings_1

open Eff_100

def field_degree_condition_1 (g d t : ℕ) : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K), Module.finrank ℚ K ≤ d →
  dim A ≤ g → {P : WittCoordinateLift A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : TranslatedThresholdFamily A | IsOfFinAddOrder P ∧ ∀ s : compatible_group_actions K, s • P = P}.encard ≤ t

def arithmetic_field_condition_1 : Prop := (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ g d, ∃ t, field_degree_condition_1 g d t) ∧
  (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → ∃ t : ℕ → ℕ → ℕ, Computable₂ t ∧ ∀ g d, field_degree_condition_1 g d (t g d))

end NumberFieldEmbeddings_1
