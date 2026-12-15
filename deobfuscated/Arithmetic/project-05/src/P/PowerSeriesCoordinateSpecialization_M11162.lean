module
public import P.ExistsChartForParameterFiber_M33429

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField MvPolynomial

theorem power_series_coordinate_specialization {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PointedFieldExtension k r)
    {σ F : Type} [Field F] [Algebra k F]
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval u p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [h_loc_16558]
  exact MvPolynomial.aeval_algebraMap_apply (FractionRing (MvPowerSeries σ F)) u p

theorem fraction_series_embedding_condition {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PointedFieldExtension k r)
    {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) {σ F : Type} [Field F]
    [Algebra k F] (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (ν : Fin Z.n → σ)
    (h_loc_1763 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries σ F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.gram_form_eq_quadratic_of_sum ω a (Z.D s)) =
      algebraMap _ _ (∑ l, aeval u (ω.c a Z.o l) * MvPowerSeries.pderiv (ν s) (u l)) := by
  simp only [PointedFieldExtension.gram_form_eq_quadratic_of_sum, map_sum, map_mul, power_series_coordinate_specialization Z e u h_loc_16558, h_loc_1763 s _ _ (h_loc_16558 _)]

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
