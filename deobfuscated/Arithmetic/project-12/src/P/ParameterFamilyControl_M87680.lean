import P.FinitelyIndexedField_M53980
import P.InvariantPairApproximation_M68678

noncomputable section
namespace w_arith.LevelSeven_1
open w_arith.PolyValuations w_arith.BaseValGeom

section
variable {F : Type} [Field F] (t : F) (A B C : F → F)
def ParameterFamilyControl (w : Valuation F Γ) : Prop := ∀ g, w (A g ^ 2) ≤ w g ∧ w (t * B g ^ 2) ≤ w g ∧ w (C g) ≤ w g
def lift (δ : F → F) (g : F) : F := A g ^ 2 * t * B g ^ 2 +
  ((δ g - 2 * A g * δ (A g) - 2 * t * B g * δ (B g) - B g ^ 2 * δ t) / 2 - C g - δ (C g)) ^ 2
end

def intermediate_field_valuation_extension_condition : Prop := Over fun p _ F _ _ D => p = 2 → ∀ z c η Φ (H : FermionicVacuumRelations D z c), IsIntegralPlanePresentation z c η Φ → H.AuxiliarySizeBounds η →
  respects_degree_bound z c η → ∀ a, GeneratedFunctionAlgebra c a ∨ a = 0 → ∃ A B C : F → F,
    (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
    (∀ ρ, SmallRangeSequence c a ρ → ParameterFamilyControl (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
    (GeneratedFunctionAlgebra c a → ParameterFamilyControl (z - algebraMap _ F a) A B C (H.u a)) ∧
    ∀ b g, GeneratedFunctionAlgebra c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1
def projective_family_bound : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F) (t : F) (A B C : F → F), w 2 < 1 → WeightedFiberEstimate 2 w δ → Odd (sum_109 (w t)) →
  (∀ g, g = A g ^ 2 + t * B g ^ 2 + 2 * C g) → ParameterFamilyControl t A B C w → QuadraticValuationEstimates w δ (lift t A B C δ)
def valuation_comparison_of_regular_derivation : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : PolynomialReconstructionConditions l D), A.InvariantPairApproximation → RegularDerivation D → indexed_field_valuation_comparison D

def field_valuation_condition_3 : Prop := rooted_direction_system_existence → intermediate_field_valuation_extension_condition → projective_family_bound → valuation_comparison_of_regular_derivation
def valuation_field_extension_condition : Prop := padic_approximate_log_existence → ProjectiveImageCriterion → valuation_hypothesis_1 → invariant_pair_prime_valuation_condition → prime_valuation_bound_1 → valuation_comparison_of_regular_derivation → regular_derivation_at_two_spec

end w_arith.LevelSeven_1
