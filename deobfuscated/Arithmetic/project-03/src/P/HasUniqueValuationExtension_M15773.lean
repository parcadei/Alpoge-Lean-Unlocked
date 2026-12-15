module
public import P.PrimeMatrixConditionOfSiegelGeometry_M45999

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Module

def valuation_field_condition_22 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], RegularFunctionField F K →
  ∀ t : K, Transcendental F t → ∀ a : F,
    {O ∈ stable_lift_count_estimate F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K

def exists_valuation_separator_1 : Prop := ∀ (K : Type) [Field K] (r : ℕ) (O : Fin r → ValuationSubring K),
  (∀ i j, i ≠ j → ¬ O i ≤ O j) → ∀ i, ∃ x : K, (O i).valuation (x - 1) < 1 ∧ ∀ j, j ≠ i → (O j).valuation x < 1

def valuation_extension_property_7 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], RegularFunctionField F K →
  ∀ O O' : ValuationSubring K, O ∈ stable_lift_count_estimate F K → O' ∈ stable_lift_count_estimate F K → O ≤ O' → O = O'

def has_unique_valuation_extension : Prop := exists_valuation_separator_1 → valuation_extension_property_7 → valuation_field_condition_22

end w_arith.tower_pairing_criterion
