module
public import P.ExistsGeometricBoundOfGenerators_M09459

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
open MvPolynomial AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def bounded_coordinates_or_eval_ne_zero : Prop := ∀ (γ : Type) [Fintype γ] (s g : ℕ) (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (c : γ → ℚ) (H : ℝ) (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K) (t : Fin s → ℚ) (ϑ : ℚ),
  card γ ≤ g → W.Monic → height_polynomial_bound g W → height_polynomial_bound g f → 1 ≤ H → (∀ k, ht (c k) ≤ H) →
  AlgebraicIndependent ℚ T → eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) T Θ W = 0 → ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap ℚ K ∘ c) T Θ W →
  eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) T Θ f ≠ 0 → eval_polynomial_mv_polynomial c t ϑ W = 0 →
    bounded_field_coordinates (G g) (G g * H) t ∨ eval_polynomial_mv_polynomial c t ϑ f ≠ 0

def polynomial_coefficient_bound_3 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ)
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ)
  (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K), card σ + r ≤ a → 𝒮.Pol_100 ρ g → 1 ≤ H →
  (∀ k, ht (c k) ≤ H) → 𝒮.Regular_1 c t ϑ → AlgebraicIndependent ℚ T → eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) T Θ 𝒮.W = 0 →
  ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap ℚ K ∘ c) T Θ 𝒮.W → ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ)
    (t₀ : Fin s → E) (h_loc_18741 : E) (h : ℝ), (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular_1 (algebraMap ℚ E ∘ c) t₀ h_loc_18741 →
    𝒮.IntegralSubsetMonomials (algebraMap ℚ E ∘ c) t₀ h_loc_18741 (fun b k => (z b k : E)) →
      bounded_field_coordinates (G g) (G g * (H + |h|)) t ∨ 𝒮.IntegralSubsetMonomials c t ϑ fun b k => (z b k : ℚ)

def growth_condition_of_triple_iterate : Prop := ∀ a G, is_monotone_majorant a G → integral_mv_polynomial_bound G → quot_of_size_height_bound G → bounded_coordinates_or_eval_ne_zero G^[3]
def coefficient_bound_of_iterated_growth : Prop := ∀ a G, is_monotone_majorant a G → bounded_coordinates_or_eval_ne_zero G^[3] → polynomial_coefficient_bound_3 a G^[6]

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
