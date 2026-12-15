module
public import P.ExistsUniversalChartOverlap_M18623
public import P.AffineChartSectionsOfSmoothCoordinates_M45340

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem AdditiveGroupFunctorLift.polynomial_condition_of_group_lift (hF : prime_ring_polynomial_factorization_condition) (hρ : Homogeneous_1 ρ) {T : PolynomialGroupFunctor ρ}
    (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) {t : ℕ} (X : AdditiveGroupFunctorLift T t) (hX : X.field_vector_matrix_condition) : X.polynomial_order_condition_5 := by
  obtain ⟨D⟩ := AdditiveGroupFunctorLift.exists_affine_chart_sections hT hX
  exact D.affine_chart_sections_of_smooth_coordinates hF hρ hT

end Corollaries_1.LogCotangent_1
