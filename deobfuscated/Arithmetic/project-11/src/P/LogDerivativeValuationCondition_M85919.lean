import P.DerivationJacobianDet_M40541

section

noncomputable section
namespace ExplicitBounds_1.IntermediateFieldValuations
open Polynomial FieldExtensionData

section Defs
variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)

def log_derivative_valuation_condition (strict : Prop) (D : Derivation ℚ M M) (g : M) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

end Defs

def is_search_approximation : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M)
    (strict : Prop)
  (D : Derivation ℚ M M) (f : M[X]) (x : M), f.eval x = 0 → x * f.derivative.eval x ≠ 0 →
  (∀ j, O.valuation (f.coeff j * x ^ j) ≤ O.valuation (x * f.derivative.eval x)) →
  (∀ i j, log_derivative_valuation_condition O strict D (f.coeff i / f.coeff j)) → log_derivative_valuation_condition O strict D x

def absolute_value_valuation_condition_14 : Prop := ∀ (M : Type) [Field M] (O : ValuationSubring M) (x : M) (R : Multiset M),
  (∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)) → ∀ j,
    O.valuation (((X - C x) * (R.map fun y => X - C y).prod).coeff j * x ^ j) ≤
      O.valuation (x * (R.map fun y => x - y).prod)

def absolute_valuation_condition_15 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (x y₀ : M) (R : Multiset M), y₀ ∈ R → y₀ ≠ x →
  (∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y)) →
  ∃ a, (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval a = 0 ∧ O.valuation (x - a) =
      O.valuation (x - y₀)

def derivation_coordinates_over_intermediate_field {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] (κ : IntermediateField ℚ K)
    (D : ι → Derivation ℚ K K) (ξ : ι → K) : Prop :=
  (∀ i, derivation_relation κ (D i)) ∧ ∀ i j, D i (ξ j) / ξ j = if i = j then 1 else 0

def adjoin_coordinates {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) (T : ι → K) :
    IntermediateField ℚ K :=
  κ ⊔ IntermediateField.adjoin ℚ (Set.range T)

def derivation_extends_to_algebraic_closure : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K),
  ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K), ∀ g : K, D' (algebraMap K _ g) =
      algebraMap K _ (D g)

end ExplicitBounds_1.IntermediateFieldValuations
