import Mathlib
import R.SchemeResolutionProperty_M25534
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ExistsBoundAfterMatrixMap_M56247
import R.PowerSeriesLiftStep_M05604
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

namespace SchemeGeometry

structure BoundaryPullbackConditions : Prop where
  resolution_of_boundary_factorization :
    ∀ (T : SchemeOverField.{u}) (_hV : T.theta_value_entry_nonvanishing) (h_arg_1747 : T.admissible_scheme_with_ideal) (j : ℕ)
      (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (boundary_ideal_sheaf T j hj).comap h = ⊤ →
      (boundary_ideal T j hj).comap h = (distinguished_ideal T).comap h
  boundary_step_of_factorization :
    ∀ (T : SchemeOverField.{u}) (_hV : T.theta_value_entry_nonvanishing) (j : ℕ) (hj : j < T.boundary.length)
      (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (boundary_ideal_sheaf T j hj).comap h = ⊤ →
      SchemeOverField.boundary_list_relation
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((boundary_at_index T j hj).eraseIdx j)))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((boundary_ideals T).eraseIdx j)))

structure BoundaryPullbackResolution (hres : scheme_resolution_property_3.{u})
    (L : scheme_parameter_type.{u}) (j : ℕ) : Prop where
  boundary_gap_condition :
    ∀ (T : SchemeOverField.{u}) (_hV : T.theta_value_entry_nonvanishing) (_hj : j < T.boundary.length) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.structure_morphism_to_spec = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
        (order_at_least_locus T.ideal T.mult).Nonempty →
        order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult = ∅ →
        ∀ (B' : BlowupSequence_1 Y), B'.length = 0 →
          compatible_blowup_sequences h B' (((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1)
  compatible_of_length_zero_1 :
    ∀ (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : BlowupSequence_1 X') (B : BlowupSequence_1 X),
      B'.length = 0 → B.length = 0 → compatible_blowup_sequences φ B' B
  blowup_sequence_compatible_2 :
    ∀ (A B : SchemeOverField.{u}) (φ : A.scheme ⟶ B.scheme) (coordinate_row_pairing : A.UltrafilterSpecialization) (bilinear_mem_shifted_stage : B.UltrafilterSpecialization),
      compatible_blowup_sequences φ coordinate_row_pairing.toBlowupSequence_1 bilinear_mem_shifted_stage.toBlowupSequence_1 →
      compatible_blowup_sequences φ (IdealSheafTowerWithProjections.compatible_tower_of_centers coordinate_row_pairing).toSchemeTowerOver.blowup_sequence_of_tower_with_centers
        (IdealSheafTowerWithProjections.compatible_tower_of_centers bilinear_mem_shifted_stage).toSchemeTowerOver.blowup_sequence_of_tower_with_centers

structure BoundaryOrderBound (n : ℕ) (L : scheme_parameter_type.{u}) (j : ℕ) : Prop where
  gap_basis_dimension_condition :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_1747 : T.admissible_scheme_with_ideal)
      (h_arg_3035 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
      (h_arg_4193 : (order_at_least_locus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      (h_arg_13408 : (boundary_ideal_sheaf T j hj).comap h = ⊤)
      (h_arg_4964 : boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 = ⊤),
      compatible_blowup_sequences
        (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
          (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
        (L (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)).toBlowupSequence_1
        (L (boundary_stage T j hj)).toBlowupSequence_1
  bounded_gap_basis_reduction :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_1747 : T.admissible_scheme_with_ideal)
      (h_arg_3035 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
      (h_arg_4193 : (order_at_least_locus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      compatible_blowup_sequences
        (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩)
          (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
        (L (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)).toBlowupSequence_1
        (L (boundary_stage_1 T j hj)).toBlowupSequence_1
  normalized_gap_basis_criterion_2 :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_1747 : T.admissible_scheme_with_ideal)
      (h_arg_3035 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
      (h_arg_4193 : (order_at_least_locus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      (h_arg_13408 : (boundary_ideal_sheaf T j hj).comap h ≠ ⊤)
      (h_arg_4964 : boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 =
        (boundary_ideal_sheaf T j hj).comap h),
      compatible_blowup_sequences
        (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
          (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
        (L (boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)).toBlowupSequence_1
        (L (boundary_stage T j hj)).toBlowupSequence_1

theorem resolution_of_boundary_order_bound (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : IdealSheafPullbackLaws.{u}) (finite_place_sum_of_projective_image : SmoothFlatness.{u}) (n : ℕ) (L : scheme_parameter_type.{u})
    (j : ℕ) (h_loc_11417 : BoundaryPullbackResolution hres L j)
    (hei_109 : BoundaryOrderBound n L j)
    (h_loc_8965 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      (order_at_least_locus T.ideal T.mult).Nonempty → boundary_component_condition hres L j T hV hj)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structure_morphism_to_spec = q) (E' : List Y.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary)
    (hV' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing)
    (h_le_52 : ((T.pullback_scheme_data Y q h).with_boundary E').dim ≤ n)
    (h_loc_12522 : ((T.pullback_scheme_data Y q h).with_boundary E').admissible_scheme_with_ideal)
    (h_loc_14862 : ((T.pullback_scheme_data Y q h).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
    (h_le_5530 : j < E'.length) :
    compatible_blowup_sequences h
      (((scheme_data_of_resolution hres).iterate_scheme_data L j
        ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1) := by
  classical
  have h_loc_2456 : ((T.pullback_scheme_data Y q h).with_boundary E').mult = T.mult := rfl
  by_cases hcs : (order_at_least_locus T.ideal T.mult).Nonempty
  · by_cases hcs' : (order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult).Nonempty
    · have h_loc_625 : boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530
          = (boundary_ideal_sheaf T j hj).comap h :=
        hbc.normalized_gap_property T hV Y q h hq E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV'
      have h_loc_18288 : AlgebraicGeometry.IsNoetherian T.scheme := scheme_noetherian T hV
      have h_loc_21216 : AlgebraicGeometry.IsNoetherian Y :=
        scheme_noetherian ((T.pullback_scheme_data Y q h).with_boundary E') hV'
      have h_loc_5207 : AlgebraicGeometry.Flat h := finite_place_sum_of_projective_image.smooth_morphism_condition T.scheme Y h inferInstance
      rw [power_series_lift_step hres L j T,
        power_series_lift_step hres L j ((T.pullback_scheme_data Y q h).with_boundary E')]
      rcases h_loc_8965 T hV hj hdim hO h_loc_16078 hcs with ⟨int_109, hpr, uniform_intermediate_valuation_condition_1, heq⟩ | ⟨int_109, hb, hpr, uniform_intermediate_valuation_condition_1, heq⟩
      · rcases h_loc_8965 ((T.pullback_scheme_data Y q h).with_boundary E') hV' h_le_5530 h_le_52 h_loc_12522 h_loc_14862 hcs' with
          ⟨hZ', h_loc_18042, h_le_3028, heq'⟩ | ⟨hZ', hb', h_loc_18042, h_le_3028, heq'⟩
        · rw [heq, heq', SchemeTowerOver.associated_tower_eq,
            SchemeTowerOver.associated_tower_eq]
          exact h_gt_5.boundary_substitution_of_mult_one T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_le_5530⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_5530⟩).subschemeι h
            (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩)
              (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
            ((boundary_pullback_congr hbc T j hj (distinguished_ideal T) (boundary_ideals T) Y h
              (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431)).flip)
            (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (boundary_stage_1 T j hj))).toSchemeTowerOver
            (IdealSheafTowerWithProjections.compatible_tower_of_centers
              (L (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530))).toSchemeTowerOver
            hpr h_loc_18042
            (h_loc_11417.blowup_sequence_compatible_2
              (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530) (boundary_stage_1 T j hj)
              (boundary_pullback_data T j hj (distinguished_ideal T) (boundary_ideals T) Y h (E'.get ⟨j, h_le_5530⟩)
                (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
              (L (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530))
              (L (boundary_stage_1 T j hj))
              (hei_109.bounded_gap_basis_reduction T hV hdim hO h_loc_16078 hj hcs Y q h hq E' h_loc_14001 h_loc_24431 hV'
                h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs' int_109 hZ'))
        · refine absurd ?_ hZ'
          rw [h_loc_625, int_109]
          exact AlgebraicGeometry.Scheme.IdealSheafData.comap_top ..
      · rcases h_loc_8965 ((T.pullback_scheme_data Y q h).with_boundary E') hV' h_le_5530 h_le_52 h_loc_12522 h_loc_14862 hcs' with
          ⟨hZ', h_loc_18042, h_le_3028, heq'⟩ | ⟨hZ', hb', h_loc_18042, h_le_3028, heq'⟩
        · have htop : (boundary_ideal_sheaf T j hj).comap h = ⊤ := h_loc_625.symm.trans hZ'
          rw [heq, heq', SchemeTowerOver.associated_tower_eq,
            SchemeTowerOver.associated_tower_eq]
          refine compatible_blowup_sequences.extended_center_tower ?_ (boundary_ideal_sheaf T j hj) hb htop
          exact h_gt_5.boundary_substitution_of_mult_one T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_le_5530⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_5530⟩).subschemeι h
            (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
              (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
            ((boundary_pullback_congr hbc T j hj (boundary_ideal T j hj) (boundary_at_index T j hj)
              Y h (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431)).flip)
            (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (boundary_stage T j hj))).toSchemeTowerOver
            (IdealSheafTowerWithProjections.compatible_tower_of_centers
              (L (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530))).toSchemeTowerOver
            hpr h_loc_18042
            (h_loc_11417.blowup_sequence_compatible_2
              (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530) (boundary_stage T j hj)
              (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
                (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
              (L (boundary_stage_1 ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530))
              (L (boundary_stage T j hj))
              (hei_109.gap_basis_dimension_condition T hV hdim hO h_loc_16078 hj hcs Y q h hq E' h_loc_14001 h_loc_24431 hV'
                h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs' int_109 htop hZ'))
        · have eva_108 : (boundary_ideal_sheaf T j hj).comap h ≠ ⊤ := fun hcc => hZ' (h_loc_625.trans hcc)
          have h_ne_zero_1195 : ideal_morphism_condition (𝟙 Y) ((boundary_ideal_sheaf T j hj).comap h) :=
            normalized_pullback_with_boundary hres h_gt_5 j T Y q h E' hV' hj h_le_5530 h_loc_625
          rw [heq, heq', SchemeTowerOver.associated_tower_eq,
            SchemeTowerOver.associated_tower_eq,
            SchemeTowerOver.extend_tower_centers_congr h_loc_625 hb' h_ne_zero_1195]
          refine compatible_blowup_sequences.extend_tower_map ?_ (boundary_ideal_sheaf T j hj) hb h_ne_zero_1195 eva_108
          exact h_gt_5.boundary_substitution_of_mult_one T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_le_5530⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_5530⟩).subschemeι h
            (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
              (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
            ((boundary_pullback_congr hbc T j hj (boundary_ideal T j hj) (boundary_at_index T j hj)
              Y h (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431)).flip)
            (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (boundary_stage T j hj))).toSchemeTowerOver
            (IdealSheafTowerWithProjections.compatible_tower_of_centers
              (L (boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530))).toSchemeTowerOver
            hpr h_loc_18042
            (h_loc_11417.blowup_sequence_compatible_2
              (boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530) (boundary_stage T j hj)
              (boundary_pullback_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) Y h
                (E'.get ⟨j, h_le_5530⟩) (boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431))
              (L (boundary_stage ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530))
              (L (boundary_stage T j hj))
              (hei_109.normalized_gap_basis_criterion_2 T hV hdim hO h_loc_16078 hj hcs Y q h hq E' h_loc_14001 h_loc_24431 hV'
                h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs' int_109 eva_108 h_loc_625))
    · have hempty : order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hcs'
      have hlen' : (((scheme_data_of_resolution hres).iterate_scheme_data L j
          ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1).length = 0 := by
        refine resolution_at_boundary_component hres n L j _ hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 ?_
        rw [h_loc_2456]
        exact hempty
      exact h_loc_11417.boundary_gap_condition T hV hj Y q h hq E' hV' hcs hempty _ hlen'
  · have hempty : order_at_least_locus T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    have h_loc_17307 : order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult = ∅ := by
      rw [smooth_pullback_boundary_condition hbc T hV Y q h hq E' T.mult, hempty]
      exact Set.preimage_empty
    have hlen : (((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1).length = 0 :=
      resolution_at_boundary_component hres n L j T hV hdim hO h_loc_16078 hj hempty
    have hlen' : (((scheme_data_of_resolution hres).iterate_scheme_data L j
        ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1).length = 0 := by
      refine resolution_at_boundary_component hres n L j _ hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 ?_
      rw [h_loc_2456]
      exact h_loc_17307
    exact h_loc_11417.compatible_of_length_zero_1 T.scheme Y h _ _ hlen' hlen

end SchemeGeometry

end SchemeGeometry_7

end
