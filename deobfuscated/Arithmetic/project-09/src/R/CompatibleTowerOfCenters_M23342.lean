import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ExistsBoundAfterMatrixMap_M56247
import R.PowerSeriesLiftStep_M05604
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

private theorem compatible_of_tower_conversion {X X' : Scheme.{u}} (φ : X' ⟶ X) (B' : BlowupSequence_1 X')
    (B : BlowupSequence_1 X) (h : scheme_data_compatible φ B' B) :
    scheme_data_compatible φ (SchemeTowerOver.to_scheme_tower B').blowup_sequence_of_tower_with_centers (SchemeTowerOver.to_scheme_tower B).blowup_sequence_of_tower_with_centers := by
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have h_loc_10252 : (SchemeTowerOver.to_scheme_tower B').blowup_sequence_of_tower_with_centers.length = B'.length := by
    rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.to_scheme_tower_length]
  have hle_127 : (SchemeTowerOver.to_scheme_tower B).blowup_sequence_of_tower_with_centers.length = B.length := by
    rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.to_scheme_tower_length]
  refine ⟨by rw [h_loc_10252, hle_127, hlen], fun i hi => σ i (hi.trans_eq h_loc_10252), ?_, ?_, ?_⟩
  · simp only [SchemeTowerOver.tower_of_centers_iso_zero, SchemeTowerOver.tower_iso_zero]
    exact h0
  · intro i hi
    simp only [SchemeTowerOver.tower_of_centers_transition_map, SchemeTowerOver.to_scheme_tower_map]
    exact hpb i (hi.trans_eq h_loc_10252)
  · intro i hi
    simp only [SchemeTowerOver.tower_center_eq, SchemeTowerOver.to_scheme_tower_center]
    exact hc i (hi.trans_eq h_loc_10252)

theorem scheme_data_compatible.compatible_tower_of_centers {A B : SchemeOverField.{u}} (φ : A.scheme ⟶ B.scheme)
    (coordinate_row_pairing : A.UltrafilterSpecialization) (bilinear_mem_shifted_stage : B.UltrafilterSpecialization)
    (h : scheme_data_compatible φ coordinate_row_pairing.toBlowupSequence_1 bilinear_mem_shifted_stage.toBlowupSequence_1) :
    scheme_data_compatible φ (IdealSheafTowerWithProjections.compatible_tower_of_centers coordinate_row_pairing).toSchemeTowerOver.blowup_sequence_of_tower_with_centers
      (IdealSheafTowerWithProjections.compatible_tower_of_centers bilinear_mem_shifted_stage).toSchemeTowerOver.blowup_sequence_of_tower_with_centers := by
  rw [IdealSheafTowerWithProjections.compatible_tower_underlying coordinate_row_pairing,
    IdealSheafTowerWithProjections.compatible_tower_underlying bilinear_mem_shifted_stage]
  exact compatible_of_tower_conversion φ _ _ h

theorem SchemeTowerOver.extend_tower_centers_congr {X : Scheme.{u}} {Z Z' : X.IdealSheafData} (h_loc_13196 : Z = Z')
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X) Z') (d : SchemeTowerOver X) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers = (SchemeTowerOver.extend_tower_map Z' hZ' d).blowup_sequence_of_tower_with_centers := by
  subst h_loc_13196
  rfl

structure SmoothFlatness : Prop where
  smooth_morphism_condition : ∀ (X Y : Scheme.{u}) (f : Y ⟶ X), AlgebraicGeometry.Smooth f →
    AlgebraicGeometry.Flat f

namespace SchemeGeometry

structure BoundaryOrderInduction (n : ℕ) (L : scheme_parameter_type.{u}) (j : ℕ) : Prop where
  normalized_gap_basis_induction :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_1747 : T.admissible_scheme_with_ideal)
      (h_arg_3035 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
      (h_arg_4193 : (order_at_least_locus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
      (_hq : h ≫ T.structure_morphism_to_spec = q) (E' : List Y.IdealSheafData)
      (h_arg_8415 : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
      (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary)
      (hV' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing)
      (h_arg_5851 : ((T.pullback_scheme_data Y q h).with_boundary E').dim ≤ n)
      (h_arg_8361 : ((T.pullback_scheme_data Y q h).with_boundary E').admissible_scheme_with_ideal)
      (h_arg_11620 : ((T.pullback_scheme_data Y q h).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
      (h_le_5530 : j < E'.length)
      (h_arg_14604 : (order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult).Nonempty)
      (h_arg_13124 : boundary_ideal_sheaf T j hj = ⊤)
      (h_arg_4964 : boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 = ⊤),
      scheme_data_compatible
        (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩)
          (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
        (L (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)).toBlowupSequence_1
        (L (boundary_stage_1 T j hj)).toBlowupSequence_1
  normalized_gap_basis_step :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_1747 : T.admissible_scheme_with_ideal)
      (h_arg_3035 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
      (h_arg_4193 : (order_at_least_locus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
      (_hq : h ≫ T.structure_morphism_to_spec = q) (E' : List Y.IdealSheafData)
      (h_arg_8415 : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
      (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary)
      (hV' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing)
      (h_arg_5851 : ((T.pullback_scheme_data Y q h).with_boundary E').dim ≤ n)
      (h_arg_8361 : ((T.pullback_scheme_data Y q h).with_boundary E').admissible_scheme_with_ideal)
      (h_arg_11620 : ((T.pullback_scheme_data Y q h).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
      (h_le_5530 : j < E'.length)
      (h_arg_14604 : (order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult).Nonempty)
      (h_arg_13124 : boundary_ideal_sheaf T j hj ≠ ⊤)
      (h_arg_4964 : boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 =
        (boundary_ideal_sheaf T j hj).comap h),
      scheme_data_compatible
        (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h (E'.get ⟨j, h_le_5530⟩)
          (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
        (L (boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)).toBlowupSequence_1
        (L (boundary_stage T j hj)).toBlowupSequence_1

def boundary_component_condition (hres : scheme_resolution_property_3.{u}) (L : scheme_parameter_type.{u}) (j : ℕ)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length) : Prop :=
  letI : AlgebraicGeometry.IsNoetherian T.scheme := scheme_noetherian T hV
  (boundary_ideal_sheaf T j hj = ⊤ ∧
      ∃ (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (boundary_stage_1 T j hj))).admissible_scheme_tower)
        (uniform_intermediate_valuation_condition_1 : (resolve_boundary_step hres noetherian_scheme_condition T j hj (distinguished_ideal T)
            (boundary_ideals T) (L (boundary_stage_1 T j hj)) hpr).SchemeTowerIdealConditions
            T.structure_morphism_to_spec T.ideal T.mult T.boundary),
        con_101 hres noetherian_scheme_condition T (fun S _ => L S) j =
          ((resolve_boundary_step hres noetherian_scheme_condition T j hj (distinguished_ideal T)
              (boundary_ideals T) (L (boundary_stage_1 T j hj)) hpr).ideal_sheaf_tower_of_centers
              T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal) ∨
    (boundary_ideal_sheaf T j hj ≠ ⊤ ∧
      ∃ (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (boundary_stage T j hj))).admissible_scheme_tower)
        (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
            (resolve_boundary_step hres noetherian_scheme_condition T j hj (boundary_ideal T j hj)
              (boundary_at_index T j hj) (L (boundary_stage T j hj)) hpr)).SchemeTowerIdealConditions
            T.structure_morphism_to_spec T.ideal T.mult T.boundary),
        con_101 hres noetherian_scheme_condition T (fun S _ => L S) j =
          ((SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
              (resolve_boundary_step hres noetherian_scheme_condition T j hj (boundary_ideal T j hj)
                (boundary_at_index T j hj) (L (boundary_stage T j hj)) hpr)).ideal_sheaf_tower_of_centers
              T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal)

theorem boundary_index_reduction (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : IdealSheafPullbackLaws.{u}) (finite_place_sum_of_projective_image : SmoothFlatness.{u}) (n : ℕ) (L : scheme_parameter_type.{u})
    (j : ℕ) (hei_109 : BoundaryOrderInduction n L j)
    (h_loc_8965 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      (order_at_least_locus T.ideal T.mult).Nonempty → boundary_component_condition hres L j T hV hj)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.structure_morphism_to_spec = q) (E' : List Y.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary)
    (hV' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing)
    (h_le_52 : ((T.pullback_scheme_data Y q h).with_boundary E').dim ≤ n)
    (h_loc_12522 : ((T.pullback_scheme_data Y q h).with_boundary E').admissible_scheme_with_ideal)
    (h_loc_14862 : ((T.pullback_scheme_data Y q h).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
    (h_le_5530 : j < E'.length) :
    scheme_data_compatible h
      (((scheme_data_of_resolution hres).iterate_scheme_data L j
        ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1) := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := scheme_noetherian T hV
  have : AlgebraicGeometry.IsNoetherian
      ((T.pullback_scheme_data Y q h).with_boundary E').scheme :=
    scheme_noetherian _ hV'
  have : AlgebraicGeometry.IsNoetherian Y := scheme_noetherian _ hV'
  have : AlgebraicGeometry.Flat h := finite_place_sum_of_projective_image.smooth_morphism_condition T.scheme Y h inferInstance
  rw [power_series_lift_step hres L j ((T.pullback_scheme_data Y q h).with_boundary E'),
    power_series_lift_step hres L j T]
  by_cases hcs : order_at_least_locus T.ideal T.mult = ∅
  · have h_lt_396 : order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [smooth_pullback_boundary_condition hbc T hV Y q h hq E' T.mult, hcs] at hx
      exact hx
    rw [resolution_of_empty_order_locus hres noetherian_scheme_condition
        ((T.pullback_scheme_data Y q h).with_boundary E') (fun S _ => L S) j h_le_5530 h_lt_396,
      resolution_of_empty_order_locus hres noetherian_scheme_condition T
        (fun S _ => L S) j hj hcs]
    exact scheme_data_compatible.compatible_of_length_zero_3 h _ _ rfl rfl
  · have h_loc_10299 : (order_at_least_locus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have h_loc_14635 : (order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult).Nonempty := by
      obtain ⟨x, hx⟩ := h_loc_10299
      obtain ⟨y, rfl⟩ := h.surjective x
      refine ⟨y, ?_⟩
      rw [smooth_pullback_boundary_condition hbc T hV Y q h hq E' T.mult]
      exact hx
    have hpre : boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530
        = (boundary_ideal_sheaf T j hj).comap h :=
      hbc.normalized_gap_property T hV Y q h hq E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV'
    have h_loc_23778 := h_loc_8965 T hV hj hdim hO h_loc_16078 h_loc_10299
    have h_loc_7426 := h_loc_8965 ((T.pullback_scheme_data Y q h).with_boundary E') hV' h_le_5530 h_le_52 h_loc_12522 h_loc_14862 h_loc_14635
    unfold boundary_component_condition at h_loc_23778 h_loc_7426
    rcases h_loc_23778 with ⟨int_109, hpr, h_arg_4096, exists_square_parameter_configuration⟩ | ⟨int_109, hb, hpr, h_arg_4096, exists_square_parameter_configuration⟩
    · rcases h_loc_7426 with ⟨hZ', h_loc_18042, h_arg_6759, h_loc_3723⟩ | ⟨hZ', h_arg_3094, h_arg_693, h_arg_6759, h_arg_5839⟩
      · rw [exists_square_parameter_configuration, h_loc_3723, SchemeTowerOver.associated_tower_eq,
          SchemeTowerOver.associated_tower_eq]
        exact h_gt_5.scheme_morphism_compatibility _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_5530⟩).subschemeι h
          (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩)
            (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
          ((boundary_pullback_congr hbc T j hj (distinguished_ideal T) (boundary_ideals T) Y h
            (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431)).flip)
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (boundary_stage_1 T j hj))).toSchemeTowerOver
          (IdealSheafTowerWithProjections.compatible_tower_of_centers
            (L (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530))).toSchemeTowerOver
          hpr h_loc_18042
          (scheme_data_compatible.compatible_tower_of_centers _ _ _
            (hei_109.normalized_gap_basis_induction T hV hdim hO h_loc_16078 hj h_loc_10299 Y q h hq E' h_loc_14001 h_loc_24431
              hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 h_loc_14635 int_109 hZ'))
      · exfalso
        have htc : (boundary_ideal_sheaf T j hj).comap h = ⊤ := by
          rw [int_109]
          simp
        exact hZ' (hpre.trans htc)
    · rcases h_loc_7426 with ⟨hZ', h_arg_693, h_arg_6759, h_arg_5839⟩ | ⟨h_arg_4964, hb', h_loc_18042, h_arg_6759, h_loc_3723⟩
      · have hcontra : (boundary_ideal_sheaf T j hj).comap h = ⊤ := by rw [← hpre]; exact hZ'
        exact absurd hcontra (comap_ne_top_1 hbc                  h (boundary_ideal_sheaf T j hj) int_109)
      · rw [exists_square_parameter_configuration, h_loc_3723, SchemeTowerOver.associated_tower_eq,
          SchemeTowerOver.associated_tower_eq]
        have h_loc_13971 : ideal_morphism_condition (𝟙 Y) ((boundary_ideal_sheaf T j hj).comap h) :=
          normalized_pullback_with_boundary hres h_gt_5 j T Y q h E' hV' hj h_le_5530 hpre
        have h_loc_19419 := h_gt_5.scheme_morphism_compatibility _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_5530⟩).subschemeι h
          (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
            (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
          ((boundary_pullback_congr hbc T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
            (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431)).flip)
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (boundary_stage T j hj))).toSchemeTowerOver
          (IdealSheafTowerWithProjections.compatible_tower_of_centers
            (L (boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530))).toSchemeTowerOver
          hpr h_loc_18042
          (scheme_data_compatible.compatible_tower_of_centers _ _ _
            (hei_109.normalized_gap_basis_step T hV hdim hO h_loc_16078 hj h_loc_10299 Y q h hq E' h_loc_14001 h_loc_24431
              hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 h_loc_14635 int_109 hpre))
        have key := h_loc_19419.extend_tower_map (boundary_ideal_sheaf T j hj) hb h_loc_13971
        rw [SchemeTowerOver.extend_tower_centers_congr hpre hb' h_loc_13971
          (resolve_boundary_step hres noetherian_scheme_condition
            ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530
            (boundary_ideal ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)
            (boundary_at_index ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)
            (L (boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)) h_loc_18042)]
        exact key

end SchemeGeometry

end SchemeGeometry_7

end
