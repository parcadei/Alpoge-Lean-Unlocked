module
public import P.FieldOfSelectedSeries_M30960
public import P.EqConstantOfPderivZero_M65196

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F}
  {r d : ℕ}

theorem power_series_constant_term_criterion [CharZero F] (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (h_loc_11205 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_loc_3015 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_mem_943 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t f))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing)
    (hψ : ∀ f, (ψ f : field_tuple F d) = algebraMap _ (field_tuple F d) (Φ f))
    (g : series_subalgebra x w)
    (hg : ∀ j, ∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t (g : MvPowerSeries T F) = 0) :
    ψ g = algebraMap (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing)
      (algebraMap F (AlgebraicClosure F)
        (MvPowerSeries.constantCoeff (g : MvPowerSeries T F))) := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hD : ∀ j, MvPowerSeries.pderiv j (Φ (g : MvPowerSeries T F)) = 0 := fun j => by
    rw [h_mem_943, hg j, map_zero]
  have hc := eq_constant_of_pderiv_zero (Φ (g : MvPowerSeries T F)) hD
  rw [h_loc_3015] at hc
  apply Subtype.ext
  rw [hψ, hc, ← IsScalarTower.algebraMap_apply]
  rfl

end Corollaries_1.GeneratedCotangent_1
