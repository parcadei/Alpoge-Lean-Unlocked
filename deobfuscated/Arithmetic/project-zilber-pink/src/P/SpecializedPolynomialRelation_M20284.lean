import P.BoundedCoordinatesOrEvalNeZero_M29136

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.CoprimeHeightEstimates
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.RelativeForm_1 (EtaleSolution height_1)
open Fintype (card)

def specialized_polynomial_relation {F K γ : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c : γ → F) (T : Fin s → K) (Θ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Prop :=
  ∀ (δ : Type) (d : δ → F), ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap F K ∘ Sum.elim c d) T Θ
    (W.map (rename (Sum.map Sum.inl id)).toRingHom)

def number_field_growth_condition_5 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
  (c : γ → F) (t : Fin s → F) (ϑ : F) (H : ℝ) (K : Type) [Field K] [Algebra F K] (T : Fin s → K) (Θ : K),
  card σ + r ≤ a → 𝒮.Pol_100 ρ g → 1 ≤ H → (∀ k, ht (c k) ≤ H) → 𝒮.Regular_1 c t ϑ → AlgebraicIndependent F T →
  eval_polynomial_mv_polynomial (algebraMap F K ∘ c) T Θ 𝒮.W = 0 → specialized_polynomial_relation c T Θ 𝒮.W →
  ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin s → E) (h_loc_18741 : E) (h : ℝ),
    (∀ b k, ht (z b k) ≤ h) → 𝒮.Regular_1 (algebraMap F E ∘ c) t₀ h_loc_18741 →
    𝒮.IntegralSubsetMonomials (algebraMap F E ∘ c) t₀ h_loc_18741 (fun b k => algebraMap F E (z b k)) →
      bounded_field_coordinates (G g) (G g * (H + |h|)) t ∨ 𝒮.IntegralSubsetMonomials c t ϑ z

def specialization_property_1 : Prop := polynomial_coefficient_bound_8 → ∀ a G, is_monotone_majorant a G → bounded_coordinates_or_eval_ne_zero G^[3] →
  number_field_growth_condition_5 a G^[4]
end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
