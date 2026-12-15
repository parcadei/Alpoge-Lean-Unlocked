module
public import P.FieldOfSelectedSeries_M30960

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem selected_series_specialization
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_ne_208 : z o = 1)
    (hxc : ∀ l, x (definable_exists_of_reindexing l) = z l)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_loc_3015 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing)
    (hψ : ∀ f, (ψ f : field_tuple F d) = algebraMap _ (field_tuple F d) (Φ f))
    (G : MvPolynomial (Fin (r + 1)) (AlgebraicClosure F))
    (hG : aeval (fun l => ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩) G = 0) :
    eval (fun l => algebraMap F (AlgebraicClosure F) (z l) /
      algebraMap F (AlgebraicClosure F) (z o)) G = 0 := by
  set E := AlgebraicClosure F
  set A := MvPowerSeries (Fin d) E
  set M := field_tuple F d
  have h1 : aeval (fun l => algebraMap A M (Φ (w (definable_exists_of_reindexing l)))) G = 0 := by
    have h := congrArg (IntermediateField.val (field_of_selected_series Φ w definable_exists_of_reindexing)) hG
    rw [map_zero, comp_aeval_apply] at h
    simpa only [IntermediateField.coe_val, hψ] using h
  have h2 : aeval (fun l => Φ (w (definable_exists_of_reindexing l))) G = 0 := by
    apply IsFractionRing.injective A M
    rw [map_zero, ← h1]
    exact comp_aeval_apply _ (IsScalarTower.toAlgHom E A M) G
  have h3 := congrArg (MvPowerSeries.constantCoeff (σ := Fin d) (R := E)) h2
  rw [map_aeval, map_zero] at h3
  have hc : (MvPowerSeries.constantCoeff (σ := Fin d) (R := E)).comp (algebraMap E A) =
      RingHom.id E := by
    ext a
    simp [A, MvPowerSeries.algebraMap_apply]
  rw [hc] at h3
  simp only [coe_eval₂Hom, h_loc_3015, hw0, hxc] at h3
  simp only [h_ne_208, map_one, div_one]
  exact h3

end Corollaries_1.GeneratedCotangent_1
