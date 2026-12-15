import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ExistsBoundAfterMatrixMap_M56247
import R.PowerSeriesLiftStep_M05604
import R.MapComapId_M17065
import R.CompatibleTowerOfCenters_M23342
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.NoetherianSchemeCondition_M87560
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.ExtendProductSucc_M94993
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem marked_reduction_successor
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u}) (h_loc_20222 : SchemeGeometry.SchemeIdealListLaws.{u})
    (n : ℕ) (L O : scheme_parameter_type.{u}) (hL : MarkedReductionCertificate (fun d => d < n) L O)
    (h_loc_8965 : ∀ (j : ℕ) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      (order_at_least_locus T.ideal T.mult).Nonempty → SchemeGeometry.boundary_component_condition hres L j T hV hj)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.with_boundary L₁).theta_value_entry_nonvanishing) (hV₂ : (T.with_boundary L₂).theta_value_entry_nonvanishing) :
    scheme_data_compatible (𝟙 T.scheme)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j₂ (T.with_boundary L₂)).toBlowupSequence_1)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j₁ (T.with_boundary L₁)).toBlowupSequence_1) := by
  classical
  by_cases hcs : (order_at_least_locus T.ideal T.mult).Nonempty
  · have hN : AlgebraicGeometry.IsNoetherian T.scheme :=
      SchemeGeometry.scheme_noetherian T hV
    have hN₁ : AlgebraicGeometry.IsNoetherian (T.with_boundary L₁).scheme :=
      SchemeGeometry.scheme_noetherian _ hV₁
    have hN₂ : AlgebraicGeometry.IsNoetherian (T.with_boundary L₂).scheme :=
      SchemeGeometry.scheme_noetherian _ hV₂
    have exists_chain_preimage : AlgebraicGeometry.Flat (𝟙 T.scheme) := inferInstance
    have h_lt_266 : j₁ < (T.with_boundary L₁).boundary.length := hj₁
    have h_lt_81 : j₂ < (T.with_boundary L₂).boundary.length := hj₂
    have hpre : SchemeGeometry.boundary_ideal_sheaf (T.with_boundary L₁) j₁ h_lt_266 =
        SchemeGeometry.boundary_ideal_sheaf (T.with_boundary L₂) j₂ h_lt_81 :=
      SchemeGeometry.boundary_ideal_congr T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    have hs₁ : _ ∨ _ := h_loc_8965 j₁ (T.with_boundary L₁) hV₁ h_lt_266 hdim hO h_loc_16078 hcs
    have hs₂ : _ ∨ _ := h_loc_8965 j₂ (T.with_boundary L₂) hV₂ h_lt_81 hdim hO h_loc_16078 hcs
    simp only [power_series_lift_step]
    rcases hs₁ with ⟨h_loc_16244, h_arg_9968, h_arg_3208, he₁⟩ | ⟨h_loc_16244, hb₁, h_arg_9968, h_arg_3208, he₁⟩
    · rcases hs₂ with ⟨h_loc_9389, h_loc_16659, h_arg_8076, he₂⟩ | ⟨h_loc_9389, hb₂, h_loc_16659, h_arg_8076, he₂⟩
      · have exists_square_parameter_configuration : scheme_data_compatible (𝟙 T.scheme)
            (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition (T.with_boundary L₂) j₂ h_lt_81
              (SchemeGeometry.distinguished_ideal (T.with_boundary L₂))
              (SchemeGeometry.boundary_ideals (T.with_boundary L₂))
              (L (SchemeGeometry.boundary_stage_1 (T.with_boundary L₂) j₂ h_lt_81)) h_loc_16659).blowup_sequence_of_tower_with_centers
            (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition (T.with_boundary L₁) j₁ h_lt_266
              (SchemeGeometry.distinguished_ideal (T.with_boundary L₁))
              (SchemeGeometry.boundary_ideals (T.with_boundary L₁))
              (L (SchemeGeometry.boundary_stage_1 (T.with_boundary L₁) j₁ h_lt_266)) h_arg_9968).blowup_sequence_of_tower_with_centers :=
          h_gt_5.scheme_morphism_compatibility T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((SchemeGeometry.boundary_pullback_congr hbc (T.with_boundary L₁) j₁ h_lt_266
              (SchemeGeometry.distinguished_ideal (T.with_boundary L₁))
              (SchemeGeometry.boundary_ideals (T.with_boundary L₁)) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (boundary_eq_comap_identity L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ h_arg_9968 h_loc_16659
            (scheme_data_compatible.compatible_tower_of_centers
              (A := SchemeGeometry.boundary_stage_1 (T.with_boundary L₂) j₂ h_lt_81)
              (B := SchemeGeometry.boundary_stage_1 (T.with_boundary L₁) j₁ h_lt_266) _ _ _
              (SchemeGeometry.resolution_certificate_induction hres h_gt_5 n L O hL hbc h_loc_20222
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_loc_14001 hV₁ hdim hO h_loc_16078 hcs hV₂ hdim hO h_loc_16078 hcs h_loc_16244))
        rw [he₁, he₂]
        simp only [SchemeTowerOver.associated_tower_eq]
        exact exists_square_parameter_configuration
      · exact absurd (hpre.symm.trans h_loc_16244) h_loc_9389
    · rcases hs₂ with ⟨h_loc_9389, h_loc_16659, h_arg_8076, he₂⟩ | ⟨h_loc_9389, hb₂, h_loc_16659, h_arg_8076, he₂⟩
      · exact absurd (hpre.trans h_loc_9389) h_loc_16244
      · have hcomap : (SchemeGeometry.boundary_ideal_sheaf (T.with_boundary L₁) j₁ h_lt_266).comap
            (𝟙 (T.with_boundary L₁).scheme) =
            SchemeGeometry.boundary_ideal_sheaf (T.with_boundary L₁) j₁ h_lt_266 := by
          rw [Scheme.IdealSheafData.comap_id]
        have h_loc_13196 : SchemeGeometry.boundary_ideal_sheaf (T.with_boundary L₂) j₂ h_lt_81 =
            (SchemeGeometry.boundary_ideal_sheaf (T.with_boundary L₁) j₁ h_lt_266).comap
              (𝟙 (T.with_boundary L₁).scheme) := hpre.symm.trans hcomap.symm
        have h_le_6015 : ideal_morphism_condition (𝟙 (T.with_boundary L₁).scheme)
            ((SchemeGeometry.boundary_ideal_sheaf (T.with_boundary L₁) j₁ h_lt_266).comap
              (𝟙 (T.with_boundary L₁).scheme)) := by
          rw [hcomap]
          exact hb₁
        have exists_square_parameter_configuration : scheme_data_compatible (𝟙 T.scheme)
            (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition (T.with_boundary L₂) j₂ h_lt_81
              (SchemeGeometry.boundary_ideal (T.with_boundary L₂) j₂ h_lt_81)
              (SchemeGeometry.boundary_at_index (T.with_boundary L₂) j₂ h_lt_81)
              (L (SchemeGeometry.boundary_stage (T.with_boundary L₂) j₂ h_lt_81)) h_loc_16659).blowup_sequence_of_tower_with_centers
            (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition (T.with_boundary L₁) j₁ h_lt_266
              (SchemeGeometry.boundary_ideal (T.with_boundary L₁) j₁ h_lt_266)
              (SchemeGeometry.boundary_at_index (T.with_boundary L₁) j₁ h_lt_266)
              (L (SchemeGeometry.boundary_stage (T.with_boundary L₁) j₁ h_lt_266)) h_arg_9968).blowup_sequence_of_tower_with_centers :=
          h_gt_5.scheme_morphism_compatibility T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((SchemeGeometry.boundary_pullback_congr hbc (T.with_boundary L₁) j₁ h_lt_266
              (SchemeGeometry.boundary_ideal (T.with_boundary L₁) j₁ h_lt_266)
              (SchemeGeometry.boundary_at_index (T.with_boundary L₁) j₁ h_lt_266) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (boundary_eq_comap_identity L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ h_arg_9968 h_loc_16659
            (scheme_data_compatible.compatible_tower_of_centers
              (A := SchemeGeometry.boundary_stage (T.with_boundary L₂) j₂ h_lt_81)
              (B := SchemeGeometry.boundary_stage (T.with_boundary L₁) j₁ h_lt_266) _ _ _
              (SchemeGeometry.resolution_certificate_shift hres h_gt_5 n L O hL hbc h_loc_20222
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_loc_14001 hV₁ hdim hO h_loc_16078 hcs hV₂ hdim hO h_loc_16078 hcs h_loc_16244))
        have hfin : scheme_data_compatible (𝟙 T.scheme)
            (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf (T.with_boundary L₂) j₂ h_lt_81) hb₂
              (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition (T.with_boundary L₂) j₂
                h_lt_81 (SchemeGeometry.boundary_ideal (T.with_boundary L₂) j₂ h_lt_81)
                (SchemeGeometry.boundary_at_index (T.with_boundary L₂) j₂ h_lt_81)
                (L (SchemeGeometry.boundary_stage (T.with_boundary L₂) j₂ h_lt_81)) h_loc_16659)).blowup_sequence_of_tower_with_centers
            (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf (T.with_boundary L₁) j₁ h_lt_266) hb₁
              (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition (T.with_boundary L₁) j₁
                h_lt_266 (SchemeGeometry.boundary_ideal (T.with_boundary L₁) j₁ h_lt_266)
                (SchemeGeometry.boundary_at_index (T.with_boundary L₁) j₁ h_lt_266)
                (L (SchemeGeometry.boundary_stage (T.with_boundary L₁) j₁ h_lt_266)) h_arg_9968)).blowup_sequence_of_tower_with_centers := by
          rw [SchemeTowerOver.extend_tower_centers_congr h_loc_13196 hb₂ h_le_6015
            (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition (T.with_boundary L₂) j₂ h_lt_81
              (SchemeGeometry.boundary_ideal (T.with_boundary L₂) j₂ h_lt_81)
              (SchemeGeometry.boundary_at_index (T.with_boundary L₂) j₂ h_lt_81)
              (L (SchemeGeometry.boundary_stage (T.with_boundary L₂) j₂ h_lt_81)) h_loc_16659)]
          exact scheme_data_compatible.extend_tower_map exists_square_parameter_configuration _ hb₁ h_le_6015
        rw [he₁, he₂]
        simp only [SchemeTowerOver.associated_tower_eq]
        exact hfin
  · have h_loc_15935 : order_at_least_locus T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    exact scheme_data_compatible.compatible_of_length_zero_3 _ _ _
      (resolution_at_boundary_component hres n L j₂ (T.with_boundary L₂) hV₂ hdim hO h_loc_16078
        hj₂ h_loc_15935)
      (resolution_at_boundary_component hres n L j₁ (T.with_boundary L₁) hV₁ hdim hO h_loc_16078
        hj₁ h_loc_15935)

theorem marked_reduction_of_lower_dimensions
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u}) (h_loc_20222 : SchemeGeometry.SchemeIdealListLaws.{u})
    (n : ℕ) (L O : scheme_parameter_type.{u}) (hL : MarkedReductionCertificate (fun d => d < n) L O)
    (h_loc_8965 : ∀ (j : ℕ) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      (order_at_least_locus T.ideal T.mult).Nonempty → SchemeGeometry.boundary_component_condition hres L j T hV hj) :
    SchemeGeometry.BoundaryListResolution hres n L :=
  ⟨fun T hV hdim hO h_loc_16078 L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_loc_14001 hV₁ hV₂ =>
    marked_reduction_successor hres h_gt_5 hbc h_loc_20222 n L O hL h_loc_8965 T hV hdim hO h_loc_16078
      L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_loc_14001 hV₁ hV₂⟩

theorem marked_reduction_induction
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u}) (h_loc_20222 : SchemeGeometry.SchemeIdealListLaws.{u})
    (n : ℕ) (L O : scheme_parameter_type.{u}) (hL : MarkedReductionCertificate (fun d => d < n) L O)
    (h_loc_8965 : ∀ (j : ℕ) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      (order_at_least_locus T.ideal T.mult).Nonempty → SchemeGeometry.boundary_component_condition hres L j T hV hj) :
    IdealSheafShiftPrinciple (fun d => d ≤ n) fun j => (scheme_data_of_resolution hres).iterate_scheme_data L j :=
  SchemeGeometry.shift_principle_of_resolution hres n L
    (marked_reduction_of_lower_dimensions hres h_gt_5 hbc h_loc_20222 n L O hL h_loc_8965)

end SchemeGeometry_7

end
