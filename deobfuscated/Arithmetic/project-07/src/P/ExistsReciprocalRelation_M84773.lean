module
public import P.SeparatingFormFamily_M18303
public import P.DedekindDifferentIdealCondition_M96168
public import P.PlaneModel_M52733

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial IntermediateField w_arith.V
open Corollaries_1.Curves_1 (IsCurveFunctionField)

def intermediate_valuation_condition_18 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, plane_parametrization_condition k t (s a)) →
    ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u ∈ V, u⁻¹ ∈ V ∧ D u ≠ 0 ∧
      (∀ a, s a / D u ∈ V) ∧ ∀ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 ∈ V

def exists_reciprocal_relation : Prop := ∀ (k K U : Type) [Field k] [Field K] [Algebra k K] (Y : U → Finset K),
  (∀ u, ∀ y ∈ Y u, y ≠ 0) → (∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u, ∀ y ∈ Y u, y ∈ V) →
    ∃ Ξ : Finset U, ∀ φ : Ξ → K, (∀ u : Ξ, φ u ∈ Y u.1) →
      ∃ P : MvPolynomial Ξ k, MvPolynomial.constantCoeff P = 0 ∧ MvPolynomial.aeval (fun u : Ξ => (φ u)⁻¹) P = 1

def invariant_family_of_reciprocal_relation : Prop := intermediate_valuation_condition_18 → exists_reciprocal_relation → SeparatingFormFamily

def intermediate_valuation_of_different_conditions : Prop := function_field_uniformizer_existence → uniformizer_derivative_integral → different_ideal_condition_4 → continuous_subfield_condition_1 → intermediate_valuation_condition_18

end w_arith.tower_pairing_criterion
