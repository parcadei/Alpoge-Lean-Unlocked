module
public import P.FiniteGroupCoordinateComparison_M87540
public import P.FilteredPairCompatible_M28274
public import P.ResidueMapValuationMatrix_M34458
import P.PreservedUnderNonnegShift_M98724
import P.BoundedParameterSetOfLoc_M68071
import P.ExistsUniformTraceBound_M30734
import P.MatrixBoundsOfEntrywiseApprox_M79006

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polar_cone_of_bounded_parameters (w : FlatUltrafilterModel L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, mem_polar_cone_1 (u i)) : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, mem_polar_cone_1 (u i)) → mem_polar_cone_1 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.is_dense_of_hypotheses
      exact Ari_102.PrimeLocalAnalysis.PrimeAverages.zero_mem_polar_cone
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.polar_cone_smul_add w.toMaskedCoefficientBounds.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem bounded_parameter_set_family (w : FlatUltrafilterModel L) {Δ : Type} {Z : characteristic_locus → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, PrimeLocalAnalysis.bou_100 Z (u i)) : PrimeLocalAnalysis.bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, PrimeLocalAnalysis.bou_100 Z (u i)) →
      PrimeLocalAnalysis.bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact pri_109 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ModularMeasure_3.exists_uniform_witt_bound_1 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem exists_uniform_ball_threshold (hH : galois_field_measure_condition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.SmallRangeSequence N), (∀ α, K.RelativeDifferentialPointData (N α)) →
    ∀ (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) {Δ : Type} [Fintype Δ] (X : characteristic_locus → Δ), siegel_uniformization_1 X →
      siegel_uniformization_1 (fun o => fun α : {α // α ≠ α₀} => iterated_ratio_closure α o) →
      Indep (fun o => fun α : {α // α ≠ α₀} => iterated_ratio_closure α o) X →
    ∀ L₀ : characteristic_locus → mem_of_coordinate_extension w.D (N α₀), siegel_uniformization_1 L₀ → Indep L₀ (fun o => (X o, fun α : {α // α ≠ α₀} => iterated_ratio_closure α o)) →
      matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN (Function.update iterated_ratio_closure α₀ L₀))) (witt_lift_matrix_condition (w.A.res p.1.P) X) ≤ 0 := by
  refine ⟨0, fun c _ cF w sc g measure_eq_2 σ p κ _ _ K α₀ N _ hN _ iterated_ratio_closure Δ _ X h_le_5808 h_mem_592 h_loc_9544 L₀ h_arg_10147 h_arg_5456 => ?_⟩
  classical
  haveI : w.W.IsDense := Ext.is_dense_of_hypotheses w.toMaskedCoefficientBounds.toExt
  set positive_pairings : characteristic_locus → ∀ α : {α // α ≠ α₀}, mem_of_coordinate_extension w.D (N α) := fun o α => iterated_ratio_closure α o with h_arg_1082
  set h_loc_10542 := Function.update iterated_ratio_closure α₀ L₀ with h_arg_13474
  set T : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (N α) := fun o α => h_loc_10542 α o with hT
  have h1 : Indep L₀ (exi_114 X positive_pairings) := h_arg_5456
  have h2 : Indep X (exi_114 L₀ positive_pairings) := (Indep.indep_pair_reassoc h1 h_loc_9544.symm).2
  have h_loc_21738 : observable_relation T (exi_114 L₀ positive_pairings) := by
    intro o o' h
    simp only [exi_114, Prod.mk.injEq] at h
    funext α
    rcases eq_or_ne α α₀ with rfl | hα
    · simp only [hT, h_arg_13474, Function.update_self, h.1]
    · simp only [hT, h_arg_13474, Function.update_of_ne hα]
      exact congrFun h.2 ⟨α, hα⟩
  have h_loc_732 : Indep X T := h2.mono (fun _ _ h => h) h_loc_21738
  obtain ⟨B, hBX, h_mem_1976⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_le_5808 h_loc_732
  have hunif : ∀ α, siegel_uniformization_1 (h_loc_10542 α) := by
    intro α
    rcases eq_or_ne α α₀ with rfl | hα
    · simpa [h_arg_13474] using h_arg_10147
    · rw [h_arg_13474, Function.update_of_ne hα]
      exact ((joint_iff_marginals_and_independence (E := fun α : {α // α ≠ α₀} => iterated_ratio_closure α.1)).mp h_mem_592).1 ⟨α, hα⟩
  set y := K.U.small_range_observable N hN h_loc_10542 with hy
  have h_le_2894 : mem_polar_cone_1 y := by
    rw [hy]; unfold com_125.Field.Quantitative_1.FlatUltrafilterModel.UltrascaleGrowthEstimates.small_range_observable
    exact polar_cone_of_bounded_parameters w _ fun α _ => (K.U.coordinate_polynomial_sum α (N α) _ _).preserved_under_nonneg_shift (h_loc_10542 α) (hunif α)
  have definable_irreducible_chart_criterion : PrimeLocalAnalysis.bou_100 T y := by
    rw [hy]; unfold com_125.Field.Quantitative_1.FlatUltrafilterModel.UltrascaleGrowthEstimates.small_range_observable
    exact bounded_parameter_set_family w _ fun α _ =>
      ((K.U.coordinate_polynomial_sum α (N α) _ _).fix (h_loc_10542 α) (hunif α)).mono (fun o o' h => congrFun h α)
  have htop : B.top w.W = witt_lift_matrix_condition w.W X := FilteredNilpotentGenerators.Is.top (W := w.W) hBX
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (B.top w.W) (B.exi_106 w.W) := filtered_pair_compatible w.toMaskedCoefficientBounds B
  have h_loc_3823 : satisfies_masked_bounds w.toMaskedCoefficientBounds (B.top w.W) := htop ▸ valuation_condition_of_local_1 hBX.exists_column_choice_for_det_product
  have h_loc_2261 : satisfies_masked_bounds w.toMaskedCoefficientBounds (B.exi_106 w.W) := filtered_generators_condition B
  have hk := weighted_and_vanishing_of_polar w.toMaskedCoefficientBounds B h_le_2894 (bou_100.exists_common_exceptional_integer (W := w.W) definable_irreducible_chart_criterion h_mem_1976)
  have hr : Mri_100.compatible_ring_filtrations (w.toMaskedCoefficientBounds.map_105 p (B.top w.W)) (w.toMaskedCoefficientBounds.map_105 p (B.exi_106 w.W)) := by
    simpa only [one_smul] using compatible_pair_smul_generators w.toMaskedCoefficientBounds p B 1
  have hrk := weighted_matrix_condition_residue_1 w.toMaskedCoefficientBounds p h_loc_3823 h_loc_2261 h_loc_8599 h_loc_8599 hk.1 hr
  have h_loc_10644 : w.map_105 p (B.top w.W) = witt_lift_matrix_condition (w.A.res p.1.P) X := by
    rw [htop]; exact residue_map_valuation_matrix w.toMaskedCoefficientBounds p h_le_5808.1
  rw [← h_loc_10644]
  have := hrk.2.1
  rw [matrix_family_pairing_comm y, hk.2.1] at this
  exact this.le

end com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure
