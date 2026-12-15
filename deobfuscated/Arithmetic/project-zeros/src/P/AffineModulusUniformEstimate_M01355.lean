module
public import P.CombineCoordinateFamilies_M58192
public import P.ExistsWittCoordinateParameters_M78215

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15

theorem affine_modulus_uniform_estimate : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → galois_weight_type L) (s : galois_weight_type L) (coordinate_field_condition_var h_loc_10179 h_loc_24982 : ι → ℕ)
      [∀ i, NeZero (coordinate_field_condition_var i)] [∀ i, NeZero (h_loc_10179 i)] [∀ i, NeZero (h_loc_24982 i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i))
      (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_10179 i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.EncodingSizeBounds m (a i) (coordinate_field_condition_var i)) →
      (∀ i, E.EncodingSizeBounds m (c i) (h_loc_10179 i)) → (∀ i, E.EncodingSizeBounds m s (h_loc_24982 i)) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (c i)) → (∀ i, E.RelativeDifferentialPointData m r (h_loc_24982 i)) → (∀ i, E.RelativeDifferentialPointData m r (h_loc_10179 i)) →
      E.coordinate_extension_condition X → E.coordinate_extension_condition W → E.coordinate_extension_condition D → siegel_uniformization_1 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      Ari_102.PrimeLocalAnalysis.Indep (fun ω => ((fun i => X i ω), (fun i => W i ω))) (fun ω i => D i ω) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c h_loc_10179 W)) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var X ⊞₂ E.residue_family_element (fun _ => s) h_loc_24982 D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c h_loc_10179 W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₀, h⟩ := FieldVolume_1.affine_modulus_complexity_bound (L := L) κ k
  refine ⟨k', c₀, ?_⟩
  intro E hE ι _ _ m r a c s coordinate_field_condition_var h_loc_10179 h_loc_24982 _ _ _ X W D hcard hr hFa hFc hFs hRs _ h_loc_22387 _ hX hW hD hXD _
  exact h E hE m r a c s coordinate_field_condition_var h_loc_10179 h_loc_24982 X W D hcard hr hFa hFc hFs hRs h_loc_22387 hX hW hD hXD

end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
