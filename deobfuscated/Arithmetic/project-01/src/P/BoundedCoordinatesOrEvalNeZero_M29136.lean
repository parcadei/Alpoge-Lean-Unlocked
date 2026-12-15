import P.UniformArithmeticBounds_M71333
import P.ExistsEmbeddingTranscendentalImage_M66545
import P.PolynomialCoefficientBound_M55684

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.CoprimeHeightEstimates
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.RelativeForm_1 (EtaleSolution height_1)
open Fintype (card)

def bounded_coordinates_or_eval_ne_zero (G : ℕ → ℕ) : Prop := ∀ (F γ : Type) [Field F] [NumberField F] [Fintype γ] (s g : ℕ)
  (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (c : γ → F) (H : ℝ) (K : Type) [Field K] [Algebra F K]
  (T : Fin s → K) (Θ : K) (t : Fin s → F) (ϑ : F), card γ ≤ g → W.Monic → height_polynomial_bound g W → height_polynomial_bound g f →
  1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T → eval_polynomial_mv_polynomial (algebraMap F K ∘ c) T Θ W = 0 →
  ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap F K ∘ c) T Θ W → eval_polynomial_mv_polynomial (algebraMap F K ∘ c) T Θ f ≠ 0 →
  eval_polynomial_mv_polynomial c t ϑ W = 0 → bounded_field_coordinates (G g) (G g * H) t ∨ eval_polynomial_mv_polynomial c t ϑ f ≠ 0

def growth_condition_of_triple_iterate : Prop := polynomial_coefficient_bound_8 → ∀ a G, is_monotone_majorant a G → integral_mv_polynomial_bound G → quot_of_size_height_bound G → bounded_coordinates_or_eval_ne_zero G^[3]
end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
