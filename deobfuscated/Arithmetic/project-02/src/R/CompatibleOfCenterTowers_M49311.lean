import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.PowerSeriesLiftStep_M05604
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.NoetherianSchemeCondition_M87560
import R.CubicSplittingHeightTransfer_M17238
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem compatible_of_center_towers {S X : Scheme.{u}} (ι : S ⟶ X) [IsClosedImmersion ι]
    (B : BlowupSequence_1 S) (B' : BlowupSequence_1 X)
    (h : blowup_sequences_compatible ι (SchemeTowerOver.to_scheme_tower B).blowup_sequence_of_tower_with_centers B') : blowup_sequences_compatible ι B B' := by
  unfold blowup_sequences_compatible at h ⊢
  simp only [SchemeTowerOver.tower_of_centers_transition_map] at h
  exact h

private theorem tower_heq_of_eq_1 (L : scheme_parameter_type.{u}) {A B : SchemeOverField.{u}} (h : A = B) :
    HEq ((L A).toBlowupSequence_1) ((L B).toBlowupSequence_1) := by
  subst h
  exact HEq.rfl

theorem compatible_of_length_zero_2 {S X : Scheme.{u}} (ι : S ⟶ X)
    [IsClosedImmersion ι] (series_evaluation_algebra : BlowupSequence_1 S) (B : BlowupSequence_1 X)
    (hBS : series_evaluation_algebra.length = 0) (hB : B.length = 0) :
    blowup_sequences_compatible ι series_evaluation_algebra B := by
  have key : ∀ i : ℕ, i ≤ series_evaluation_algebra.length → i = 0 := by
    intro i hi
    omega
  unfold blowup_sequences_compatible
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg series_evaluation_algebra.extend_by_product (key i hi)) ≫ series_evaluation_algebra.isoZero.hom ≫ ι ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.extend_by_product (key i hi)).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem compatible_of_ideal_tower (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization)
    {Y : Scheme.{u}} (ι : T.scheme ⟶ Y) [IsClosedImmersion ι] (B : BlowupSequence_1 Y)
    (h : blowup_sequences_compatible ι (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.blowup_sequence_of_tower_with_centers B) :
    blowup_sequences_compatible ι s.toBlowupSequence_1 B := by
  rw [IdealSheafTowerWithProjections.compatible_tower_underlying] at h
  exact compatible_of_center_towers ι s.toBlowupSequence_1 B h

namespace SchemeGeometry

theorem distinguished_ideal_comap (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (has_fderiv_at_im_of_has_deriv_at : T.ideal = ideal_sheaf_image_1 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    (SchemeGeometry.distinguished_ideal T).comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
  unfold SchemeGeometry.distinguished_ideal
  rw [Scheme.IdealSheafData.comap_id, has_fderiv_at_im_of_has_deriv_at]
  exact map_comap_closed_immersion _ J

theorem boundary_erase_map_comap (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((SchemeGeometry.boundary_ideals T).eraseIdx j)) =
      List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (T.boundary.eraseIdx j) := by
  unfold SchemeGeometry.boundary_ideals
  have h1 : List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary
      = T.boundary := by
    simp [Scheme.IdealSheafData.comap_id]
  rw [h1]
  have hlen : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  rw [← hlen, List.take_length]

theorem boundary_stage_eq_subst (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (has_fderiv_at_im_of_has_deriv_at : T.ideal = ideal_sheaf_image_1 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    SchemeGeometry.boundary_stage_1 T j hj =
      T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j)) := by
  have h1 := SchemeGeometry.distinguished_ideal_comap T j hj J has_fderiv_at_im_of_has_deriv_at
  have h2 := SchemeGeometry.boundary_erase_map_comap T j hj
  unfold SchemeGeometry.boundary_stage_1 SchemeGeometry.replace_boundary_data SchemeOverField.subst
  rw [h1, h2]

end SchemeGeometry

theorem admissible_dimension_bound (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O) (j : ℕ)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec, T.finite_type_ideal_condition hft)
    (hj : j < T.boundary.length) (hm : T.mult = 1)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (h_mem_788 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).theta_value_entry_nonvanishing)
    (h_arg_4233 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).dim < T.dim)
    (has_fderiv_at_im_of_has_deriv_at : T.ideal = ideal_sheaf_image_1 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    blowup_sequences_compatible (T.boundary.get ⟨j, hj⟩).subschemeι
      (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j)))).toBlowupSequence_1
      ((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1 := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    SchemeGeometry.scheme_noetherian T hV
  by_cases hcs : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have hsub : (↑T.ideal.support : Set ↥T.scheme) ⊆ order_at_least_locus T.ideal T.mult := by
      intro x hx
      rw [hm]
      exact (order_one_locus_iff_support T.ideal x).mpr hx
    rw [hcs] at hsub
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := Set.subset_empty_iff.mp hsub
    have h_loc_11168 : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.eq_top_iff_support_empty T.ideal).mpr hsupp
    have h_loc_21070 : J = ⊤ := by
      have h2 : (ideal_sheaf_image_1 (T.boundary.get ⟨j, hj⟩).subschemeι J).comap
          (T.boundary.get ⟨j, hj⟩).subschemeι = J :=
        map_comap_closed_immersion (T.boundary.get ⟨j, hj⟩).subschemeι J
      rw [← has_fderiv_at_im_of_has_deriv_at, h_loc_11168] at h2
      rw [← h2]
      simp
    have h0 : order_at_least_locus (⊤ : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData) 1
        = (∅ : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      simp [order_locus_top]
    have h_loc_20357 : order_at_least_locus
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).ideal
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).mult =
        (∅ : Set ↥(T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).scheme) := by
      rw [SchemeOverField.subst_ideal, SchemeOverField.subst_mult, h_loc_21070, hm]
      exact h0
    refine compatible_of_length_zero_2 _ _ _ ?_ ?_
    · exact hL.scheme_with_ideal_condition_1 _ h_mem_788 (lt_of_lt_of_le h_arg_4233 hdim) h_loc_20357
    · exact resolution_at_boundary_component hres n L j T hV hdim hO
        (hD hV.membership_eq) hj hcs
  · have h_loc_22673 : SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ :=
      h_gt_5.boundary_ideal_sheaf_eq_top_of_mult_eq_one T hV j hj J hm h_mem_788 has_fderiv_at_im_of_has_deriv_at
    rcases SchemeGeometry.boundary_component_of_normalized_gap_basis hres h_gt_5 L j T hV hj hO
        (hD hV.membership_eq) hcs with
      ⟨-, hpr, h_loc_18299, exists_square_parameter_configuration⟩ | ⟨eva_108, -⟩
    · have hT : SchemeGeometry.boundary_stage_1 T j hj =
          T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)) :=
        SchemeGeometry.boundary_stage_eq_subst T j hj J has_fderiv_at_im_of_has_deriv_at
      have h_mem_2347 : HEq ((L (SchemeGeometry.boundary_stage_1 T j hj)).toBlowupSequence_1)
          ((L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toBlowupSequence_1) := tower_heq_of_eq_1 L hT
      have hE : (L (SchemeGeometry.boundary_stage_1 T j hj)).toBlowupSequence_1 =
          (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toBlowupSequence_1 := eq_of_heq h_mem_2347
      rw [power_series_lift_step, exists_square_parameter_configuration h_loc_18299, ← hE,
        SchemeTowerOver.associated_tower_eq]
      have inst : IsClosedImmersion (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
      exact @compatible_of_ideal_tower (SchemeGeometry.boundary_stage_1 T j hj)
        (L (SchemeGeometry.boundary_stage_1 T j hj)) T.scheme
        (T.boundary.get ⟨j, hj⟩).subschemeι inst _
        (closed_immersion_resolution_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver
          hres noetherian_scheme_condition hpr)
    · exact absurd h_loc_22673 eva_108

end SchemeGeometry_7

end
