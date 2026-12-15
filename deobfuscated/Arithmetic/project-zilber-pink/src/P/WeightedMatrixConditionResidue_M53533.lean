module
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L)

theorem weighted_matrix_condition_residue_1 {u u' y : h.W.M.F} (hu : satisfies_masked_bounds h u) (hu' : satisfies_masked_bounds h u')
    (h_loc_8599 : Mri_100.compatible_ring_filtrations u u') (h0 : u ⊞₂ u' = 0) (hk : Mri_100.weighted_witt_matrix_condition u u' y)
    (hr : Mri_100.compatible_ring_filtrations (h.map_105 p u) (h.map_105 p u')) :
    Mri_100.weighted_witt_matrix_condition (h.map_105 p u) (h.map_105 p u') (h.map_105 p y) ∧ matrix_family_bilinear_form (h.map_105 p y) (h.map_105 p u) = matrix_family_bilinear_form y u ∧
      h.map_105 p (y ⊞₂ u) = h.map_105 p y ⊞₂ h.map_105 p u := by
  have key : ∀ a b : h.W.M.F, matrix_family_bilinear_form a b ≤ matrix_family_bilinear_form (h.map_105 p a) (h.map_105 p b) :=
    fun a b => (Mri_100.pairing_le_and_norm_eq _ (fun S => (h.res p).eventually_exists_bounded_ratio_multiplier_1 S) (h.res p).red_top a b).1
  have matrix_comparison_of_local_data := (h_loc_8599.filtration_split_iff y).1 hk
  have hle := hr.bilinear_le_adjoint_transform (h.map_105 p y)
  have h1 := key y u
  have h2 := key y u'
  have hip : matrix_family_bilinear_form (h.map_105 p y) (h.map_105 p u) = matrix_family_bilinear_form y u := by linarith
  refine ⟨(hr.filtration_split_iff _).2 (by linarith), hip, ?_⟩
  exact Mri_100.transfer_cone_add _ (fun S => (h.res p).eventually_exists_bounded_ratio_multiplier_1 S) (h.res p).red_top y u hip

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1
