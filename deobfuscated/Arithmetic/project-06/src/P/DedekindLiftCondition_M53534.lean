import P.FieldErrorEstimate_M44786
import P.ProjectiveImageCriterion_M60333
import P.IteratedGrowthBound_M71186
import P.MvPolynomialRelationCondition_M70657

noncomputable section
namespace w_arith.HeightOneArithmetic
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition

def bounded_separable_integer_multiple : Prop := ∀ (g : ℕ) (k σ : Type) [Field k] [CharZero k] (θ : k) (Φ : MvPolynomial (Option σ) ℤ),
  let Ψ : MvPolynomial σ k := aeval (fun o : Option σ => o.elim (C θ) X) Φ
  (Exceptional_1 g fun _ : Unit => θ) → Bounded_1 g Φ → Ψ ≠ 0 →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded_1 ((g + 2) ^ 6) H ∧ Ψ ∣ map (Int.castRingHom k) H

def dedekind_lift_condition : Prop := Pol_100.polynomial_specialization_condition_50 → bounded_separable_integer_multiple
def number_field_polynomial_condition_22 : Prop := AffineRatioCover.arithmetic_relation_condition_3 → AffineRatioCover.polynomial_coordinate_condition_1 → AffineRatioCover.number_field_polynomial_hypothesis → bounded_separable_integer_multiple →
  (∀ (P : Pair) (f : P.K), P.is_regular_differential 1 0 f → height_pair_condition P 1 0 f) →
  ∀ A e err, uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) A e err →
    field_error_estimate (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6)
def field_approximation_error_of_effective_vojta : Prop := AbsoluteValueExtensionLaws → ∀ e err, effective_vojta_conjecture e err → field_approximation_error_bound e err
def polynomial_ring_condition_2 : Prop := (∀ g j, combined_growth_factorial_bound g j ≤ vojta_index_bound g j) → effective_vojta_with_iterated_growth → intermediate_number_field_property_5

end w_arith.HeightOneArithmetic
