module
public import P.FilteredPairCompatible_M28274
public import P.WeightedFiberEstimateOfEntropy_M11483
public import P.ExistsIterateCloseToConstant_M47972
import P.ScaledDistanceComparison_M31661
import P.WeightedFiberEstimate_M51880
import P.PrimeWeightBoundOfUniformEstimate_M53282
import P.DistFixedTripotentLe_M14136
import P.PreservedUnderNonnegShift_M98724
import P.MaskedCoefficientConditionOfBounds_M59638
import P.EqZeroOfDerivationRelation_M34779
import P.EntropyLeLogCardOfLoc_M03106
import P.ExistsUniformTraceBound_M30734
import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.NumberFieldMeasure_13
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem local_uniform_independent_family (p : PadicComplexValuation L) {Γ₁ : Type} {W₁ : characteristic_locus → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, characteristic_locus → Θ α} (hV : siegel_uniformization_1 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : mem_polar_cone_1 Λ) (h_loc_24272 : PrimeLocalAnalysis.bou_100 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, characteristic_locus → Γ α} (hE : ∀ α, observable_relation (E α) W₁) (h_loc_24041 : joint_observable_condition E) (s : κ → ℝ≥0) :
    (w.exists_alg_closed_valuation_extension p).b (Λ ⊞₂ witt_lift_matrix_condition w.W fun o α => V α o)
        ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (com_125.exists_iterate_close_to_constant w.W (fun α => exi_114 (E α) (V α)) s)) ≤
      (w.exists_alg_closed_valuation_extension p).b Λ ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (com_125.exists_iterate_close_to_constant w.W (fun α => exi_114 (E α) (V α)) s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  classical
  haveI : w.W.IsDense := Ext.is_dense_of_hypotheses w.toMaskedCoefficientBounds.toExt
  set z := com_125.exists_iterate_close_to_constant w.W (fun α => exi_114 (E α) (V α)) s with hz
  obtain ⟨B, h_loc_16392, h_mem_1976⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hV hVW
  have htop : B.top w.W = witt_lift_matrix_condition w.W (fun o α => V α o) := FilteredNilpotentGenerators.Is.top (W := w.W) h_loc_16392
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (B.top w.W) (B.exi_106 w.W) := subspace_bound_condition.filtered_pair_compatible w.toMaskedCoefficientBounds B
  have hsum' : B.exi_106 w.W ⊞₂ B.top w.W = 0 := by rw [binary_sum_comm]; exact h_loc_8599
  have h_loc_3823 : satisfies_masked_bounds w.toMaskedCoefficientBounds (B.top w.W) := htop ▸ valuation_condition_of_local_1 h_loc_16392.exists_column_choice_for_det_product
  have h_loc_2261 : satisfies_masked_bounds w.toMaskedCoefficientBounds (B.exi_106 w.W) := filtered_generators_condition B
  have h_ne_zero_8 : (B.top w.W).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_loc_3823.projection_eq_zero_of_galois
  have h_loc_7973 : (B.exi_106 w.W).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_loc_2261.projection_eq_zero_of_galois
  have h_loc_11652 := subspace_bound_condition.weighted_and_vanishing_of_polar w.toMaskedCoefficientBounds B hΛ (bou_100.exists_common_exceptional_integer (W := w.W) h_loc_24272 h_mem_1976)
  have hx0 : (Λ ⊞₂ B.top w.W).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, hΛ.mul_volume_ball_le_lintegral_of_circle_average, h_ne_zero_8, add_zero]
  have hxk : Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (Λ ⊞₂ B.top w.W) :=
    subspace_bound_condition.weighted_matrix_condition_add_1 w.toMaskedCoefficientBounds B h_loc_11652.1 (Mri_100.compatible_ring_filtrations.weighted_matrix_condition_self h_loc_8599)
  have hip : matrix_family_bilinear_form (Λ ⊞₂ B.top w.W) (B.exi_106 w.W) + matrix_family_bilinear_form (Λ ⊞₂ B.top w.W) (B.top w.W) = 0 := by
    have := (Mri_100.compatible_ring_filtrations.filtration_split_iff h_loc_8599 _).1 hxk; linarith
  have residue_matrix_finset_property := bilinear_distance_estimate_1 (w.exists_alg_closed_valuation_extension p) (x := Λ ⊞₂ B.top w.W) hx0 h_loc_7973 h_ne_zero_8 hsum'
    (h_loc_2261.dist_smul_image (masked_coefficient_condition_of_bounds _) p h_loc_3823) hip (GaloisNumberField.chart_density_eq_zero (w.exists_alg_closed_valuation_extension p) z)
  rw [Mri_100.compatible_ring_filtrations.double_translate_eq_self h_loc_8599 h_loc_11652.1] at residue_matrix_finset_property
  have h_mem_798 : ∀ α, Loc (E α) := fun α => hW₁.smooth_curve_pair_function (hE α)
  have h_loc_24996 : ∀ α, observable_relation (V α) (fun o α => V α o) := fun α o o' h => congrFun h α
  have h_subset_77 : ∀ α, Loc (V α) := fun α => hV.1.smooth_curve_pair_function (h_loc_24996 α)
  have h_loc_8439 : z.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [hz, com_125.exists_iterate_close_to_constant, projection_weighted_sum_eq_zero]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Mri_100.residue_weight_eq_succ, (valuation_condition_of_local_1 (h := w.toMaskedCoefficientBounds) ((h_mem_798 α).exi_114 (h_subset_77 α))).projection_eq_zero_of_galois, mul_zero]
  have hb := NormalizedMeasureAction_1.valuation_extension_weight_eq w.toMaskedCoefficientBounds p (B.exi_106 w.W) z
  rw [normalize_eq_self_of_zero h_loc_7973, normalize_eq_self_of_zero h_loc_8439] at hb
  have h_loc_7251 : ∀ α, -Real.log (Fintype.card (Θ α)) ≤ matrix_family_bilinear_form (B.exi_106 w.W) (witt_lift_matrix_condition w.W (exi_114 (E α) (V α))) := by
    intro α
    have hind : Indep (E α) (V α) := hVW.symm.mono (hE α) (h_loc_24996 α)
    rw [(independent_sum_and_orthogonality (W := w.W) hind).1]
    have h1 := pairing_box_add_of_opposite (B.exi_106 w.W) (witt_lift_matrix_condition w.W (E α)) (witt_lift_matrix_condition w.W (V α))
    have h_loc_22671 : matrix_family_bilinear_form (B.exi_106 w.W) (witt_lift_matrix_condition w.W (E α)) = 0 :=
      (subspace_bound_condition.weighted_and_vanishing_of_polar w.toMaskedCoefficientBounds B (valuation_condition_of_local_1 (h_mem_798 α)).preserved_under_nonneg_shift
        (bou_100.exists_common_exceptional_integer (W := w.W) ((bounded_parameter_set_of_loc (W := w.W) (h_mem_798 α)).mono (hE α)) h_mem_1976)).2.2
    have h_loc_19596 := subspace_bound_condition.top_matrix_condition w.toMaskedCoefficientBounds B (PrimeIndexedMeasures.evaluation_of_bounded_parameters (W := w.W) h_loc_16392 ((bounded_parameter_set_of_loc (W := w.W) (h_subset_77 α)).mono (h_loc_24996 α)))
    have hVs := (Mri_100.compatible_ring_filtrations.filtration_split_iff h_loc_8599 _).1 h_loc_19596
    have h_ne_131 : matrix_family_bilinear_form (witt_lift_matrix_condition w.W (V α)) (B.top w.W) = H (V α) := by
      rw [matrix_family_pairing_comm, htop]; exact pairing_eq_entropy_of_observable hV.1 (h_loc_24996 α)
    have hH := com_125.entropy_le_log_card_of_loc (h_subset_77 α)
    rw [matrix_family_pairing_comm (B.exi_106 w.W) (witt_lift_matrix_condition w.W (V α))] at h1
    linarith
  have hei_109 : -(∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α))) ≤ matrix_family_bilinear_form (B.exi_106 w.W) z := by
    refine le_trans ?_ (PrimeLocalAnalysis.sum_bilinear_form_le (B.exi_106 w.W) Finset.univ _)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [matrix_family_bilinear_form_smul_right]
    have := mul_le_mul_of_nonneg_left (h_loc_7251 α) (NNReal.coe_nonneg (s α))
    linarith
  rw [← htop]
  linarith

end com_125.Field.Quantitative_1.NumberFieldMeasure_13
