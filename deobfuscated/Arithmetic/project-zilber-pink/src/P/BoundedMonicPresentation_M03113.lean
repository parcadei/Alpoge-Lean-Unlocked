import P.SpecializedPolynomialRelation_M20284
import P.FormHeightBound_M58243

namespace w_arith.FieldPointFunctor
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses

def number_field_degree_condition_14 : Prop := EffectiveHeightBounds.exponential_integrability_inequality.section_frame_intermediate_field_condition → ∀ a G G', SiegelGeneratorStep a G G' → quot_of_size_height_bound G →
  valuation_extension_polynomial_estimate a G → valuation_extension_bound a G → integral_mv_polynomial_bound G → valuation_extension_integrality_condition a G → bounded_coordinates_or_integral_monomials_1 a G'

end w_arith.FieldPointFunctor

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.CoprimeHeightEstimates
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.RelativeForm_1 (EtaleSolution height_1)
open Fintype (card)

def bounded_monic_presentation (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F K γ : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s g : ℕ) (c : γ → F) (T : Fin s → K) (Θ : K) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (H : ℝ),
  s ≤ a → card γ ≤ g → W.Monic → height_polynomial_bound g W → 1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T →
  eval_polynomial_mv_polynomial (algebraMap F K ∘ c) T Θ W = 0 → ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap F K ∘ c) T Θ W →
    ∃ (δ : Type) (_ : Fintype δ) (d : δ → F) (W₁ : Polynomial (MvPolynomial ((γ ⊕ δ) ⊕ Fin s) ℤ)),
      W₁.Monic ∧ card δ ≤ G g ∧ height_polynomial_bound (G g) W₁ ∧ (∀ k, ht (d k) ≤ G^[3] g * H) ∧
      eval_polynomial_mv_polynomial (algebraMap F K ∘ Sum.elim c d) T Θ W₁ = 0 ∧
      ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap F K ∘ Sum.elim c d) T Θ W₁ ∧ specialized_polynomial_relation (Sum.elim c d) T Θ W₁

def bounded_monic_presentation_of_majorant : Prop := ∀ a G, is_monotone_majorant a G → quot_of_size_height_bound G → valuation_extension_integrality_condition a G → bounded_monic_presentation a G

def number_field_height_condition_15 : Prop := polynomial_coefficient_bound_8 → has_common_zero_1 → (∀ G, quot_of_size_height_bound G → coordinate_bound_of_specialization_zero G) →
  number_field_polynomial_bound_98 → arithmetic_polynomial_condition_41 → form_height_bound → bounded_monic_presentation_of_majorant → growth_condition_of_triple_iterate → specialization_property_1 →
  w_arith.FieldPointFunctor.number_field_degree_condition_14

end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
