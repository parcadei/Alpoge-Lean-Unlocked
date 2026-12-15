import Mathlib
import R.SchemeResolutionProperty_M25534
import R.CompatibleBlowupStep_M30114
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.CompatibleBlowupStep_M84508
import R.FiniteBlowupSequenceOfRelation_M78985
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ExistsBoundAfterMatrixMap_M56247
import R.PowerSeriesLiftStep_M05604
import R.CompatibleTowerOfCenters_M23342
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.NoetherianSchemeCondition_M87560
import R.SmoothPushforward_M01475
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

noncomputable abbrev base_field_fiber (T : SchemeOverField.{u}) (K : Type u) [Field K]
    (f : T.base →+* K) :=
  CategoryTheory.Limits.pullback.fst T.structure_morphism_to_spec (SchemeGeometry_7.spec_map_of_field_hom T.base K f)

theorem boundary_prefix_invariance (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData) (h_le_5530 : j < E'.length)
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary) :
    E'.get ⟨j, h_le_5530⟩ = (T.boundary.get ⟨j, hj⟩).comap (base_field_fiber T K f) := by
  have hj' : j < (T.stable_under_base_changed_endomorphism K f).boundary.length := by
    have h := congrArg List.length h_loc_24431
    simp only [List.length_take] at h
    omega
  have h1 : E'.get ⟨j, h_le_5530⟩ = (T.stable_under_base_changed_endomorphism K f).boundary.get ⟨j, hj'⟩ :=
    get_eq_of_take_eq E' (T.stable_under_base_changed_endomorphism K f).boundary j h_loc_24431 h_le_5530 hj'
  have key : ∀ (hh :
      j < (List.map (fun D => D.comap (base_field_fiber T K f)) T.boundary).length),
      (List.map (fun D => D.comap (base_field_fiber T K f)) T.boundary)[j]'hh
        = (T.boundary[j]'hj).comap (base_field_fiber T K f) := by
    intro hh
    simp
  exact h1.trans (key hj')

structure FiberIdealOrderLaws : Prop where
  field_specialization_1 :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (K : Type u) [Field K] (f : T.base →+* K)
      (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData) (m : ℕ),
      order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal m =
        (base_field_fiber T K f) ⁻¹' order_at_least_locus T.ideal m
  field_base_change_condition_2 :
    ∀ (T : SchemeOverField.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (base_field_fiber T K f)
  surjective_proj :
    ∀ (T : SchemeOverField.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (base_field_fiber T K f)
  char_zero_specialization_1 :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E' →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_5530 : j < E'.length),
        List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary →
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing →
        SchemeGeometry.boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 =
          (SchemeGeometry.boundary_ideal_sheaf T j hj).comap (base_field_fiber T K f)

structure BoundaryLocusEstimate (n : ℕ) (L : scheme_parameter_type.{u}) (j : ℕ) : Prop where
  normalized_gap_basis_induction :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_1747 : T.admissible_scheme_with_ideal)
      (h_arg_3035 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
      (h_arg_4193 : (order_at_least_locus T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
      (h_arg_8415 : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E')
      (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary)
      (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
      (h_arg_5851 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').dim ≤ n)
      (h_arg_8361 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').admissible_scheme_with_ideal)
      (h_arg_11620 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
      (h_le_5530 : j < E'.length)
      (h_arg_14604 : (order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal T.mult).Nonempty)
      (h_arg_13124 : SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤)
      (h_arg_4964 : SchemeGeometry.boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 = ⊤),
      scheme_data_compatible
        (SchemeGeometry.boundary_pullback_data T j hj (SchemeGeometry.distinguished_ideal T)
          (SchemeGeometry.boundary_ideals T) (T.stable_under_base_changed_endomorphism K f).scheme (base_field_fiber T K f)
          (E'.get ⟨j, h_le_5530⟩) (boundary_prefix_invariance T j hj K f E' h_le_5530 h_loc_24431))
        (L (SchemeGeometry.boundary_stage_1 ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530)).toBlowupSequence_1
        (L (SchemeGeometry.boundary_stage_1 T j hj)).toBlowupSequence_1
  normalized_gap_basis_step :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_1747 : T.admissible_scheme_with_ideal)
      (h_arg_3035 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
      (h_arg_4193 : (order_at_least_locus T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
      (h_arg_8415 : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E')
      (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary)
      (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
      (h_arg_5851 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').dim ≤ n)
      (h_arg_8361 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').admissible_scheme_with_ideal)
      (h_arg_11620 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
      (h_le_5530 : j < E'.length)
      (h_arg_14604 : (order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal T.mult).Nonempty)
      (h_arg_13124 : SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤)
      (h_arg_4964 : SchemeGeometry.boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 =
        (SchemeGeometry.boundary_ideal_sheaf T j hj).comap (base_field_fiber T K f)),
      scheme_data_compatible
        (SchemeGeometry.boundary_pullback_data T j hj (SchemeGeometry.boundary_ideal T j hj)
          (SchemeGeometry.boundary_at_index T j hj) (T.stable_under_base_changed_endomorphism K f).scheme
          (base_field_fiber T K f) (E'.get ⟨j, h_le_5530⟩)
          (boundary_prefix_invariance T j hj K f E' h_le_5530 h_loc_24431))
        (L (SchemeGeometry.boundary_stage ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530)).toBlowupSequence_1
        (L (SchemeGeometry.boundary_stage T j hj)).toBlowupSequence_1

theorem boundary_estimate_induction (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u}) (h_arg_2791 : FiberIdealOrderLaws.{u}) (n : ℕ)
    (L : scheme_parameter_type.{u}) (j : ℕ) (hei_109 : BoundaryLocusEstimate n L j)
    (h_arg_14611 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      order_at_least_locus T.ideal T.mult ≠ ∅ → SchemeGeometry.boundary_component_condition hres L j T hV hj)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary)
    (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
    (h_le_52 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').dim ≤ n)
    (h_loc_12522 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').admissible_scheme_with_ideal)
    (h_loc_14862 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
    (h_le_5530 : j < E'.length) :
    scheme_data_compatible (base_field_fiber T K f)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).toBlowupSequence_1)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1) := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    SchemeGeometry.scheme_noetherian T hV
  have h_loc_12246 : AlgebraicGeometry.IsNoetherian ((T.stable_under_base_changed_endomorphism K f).with_boundary E').scheme :=
    SchemeGeometry.scheme_noetherian _ hV'
  have : AlgebraicGeometry.IsNoetherian (T.stable_under_base_changed_endomorphism K f).scheme := h_loc_12246
  have : AlgebraicGeometry.IsNoetherian
      (CategoryTheory.Limits.pullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f)) := h_loc_12246
  have : AlgebraicGeometry.Flat (base_field_fiber T K f) := h_arg_2791.field_base_change_condition_2 T K f
  have : AlgebraicGeometry.Flat
      (show (T.stable_under_base_changed_endomorphism K f).scheme ⟶ T.scheme from base_field_fiber T K f) :=
    h_arg_2791.field_base_change_condition_2 T K f
  have : AlgebraicGeometry.Flat
      (show ((T.stable_under_base_changed_endomorphism K f).with_boundary E').scheme ⟶ T.scheme from
        base_field_fiber T K f) := h_arg_2791.field_base_change_condition_2 T K f
  have h_surj_6 : AlgebraicGeometry.Surjective (base_field_fiber T K f) :=
    h_arg_2791.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show (T.stable_under_base_changed_endomorphism K f).scheme ⟶ T.scheme from base_field_fiber T K f) :=
    h_arg_2791.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show ((T.stable_under_base_changed_endomorphism K f).with_boundary E').scheme ⟶ T.scheme from
        base_field_fiber T K f) := h_arg_2791.surjective_proj T K f
  have h_loc_2456 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').mult = T.mult := by
    rw [SchemeOverField.with_boundary_mult, SchemeOverField.base_change_mult]
  have h_loc_12563 : order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal T.mult =
      (base_field_fiber T K f) ⁻¹' order_at_least_locus T.ideal T.mult :=
    h_arg_2791.field_specialization_1 T hV K f E' T.mult
  by_cases hcs : order_at_least_locus T.ideal T.mult = ∅
  · have h_loc_7654 : order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E').mult = ∅ := by
      rw [h_loc_2456, h_loc_12563, hcs]
      exact Set.preimage_empty
    exact scheme_data_compatible.compatible_of_length_zero_3 _ _ _
      (resolution_at_boundary_component hres n L j _ hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 h_loc_7654)
      (resolution_at_boundary_component hres n L j T hV hdim hO h_loc_16078 hj hcs)
  · have h_loc_10299 : (order_at_least_locus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hcs
    have h_loc_14635 : (order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal T.mult).Nonempty := by
      rw [h_loc_12563]
      exact h_loc_10299.preimage h_surj_6.surj
    have hcs' : order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E').mult ≠ ∅ := by
      rw [h_loc_2456]
      exact Set.nonempty_iff_ne_empty.1 h_loc_14635
    have hpre : SchemeGeometry.boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 =
        (SchemeGeometry.boundary_ideal_sheaf T j hj).comap (base_field_fiber T K f) :=
      h_arg_2791.char_zero_specialization_1 T hV K f E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV'
    rw [power_series_lift_step hres L j ((T.stable_under_base_changed_endomorphism K f).with_boundary E'),
      power_series_lift_step hres L j T]
    rcases SchemeGeometry.boundary_component_of_normalized_gap_basis hres h_gt_5 L j T hV hj hO h_loc_16078 hcs with
      ⟨int_109, hpr, h_loc_18299, heq⟩ | ⟨int_109, hb, hpr, h_loc_18299, heq⟩
    · have hZ' : SchemeGeometry.boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 = ⊤ := by
        rw [hpre, int_109]
        simp
        rfl
      rcases SchemeGeometry.boundary_component_of_normalized_gap_basis hres h_gt_5 L j ((T.stable_under_base_changed_endomorphism K f).with_boundary E')
          hV' h_le_5530 h_loc_12522 h_loc_14862 hcs' with ⟨-, h_loc_14774, h_loc_10163, heq2⟩ | ⟨hZ2, -⟩
      · have h_loc_20391 := hei_109.normalized_gap_basis_induction T hV hdim hO h_loc_16078 hj h_loc_10299 K f E' h_loc_14001
          h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 h_loc_14635 int_109 hZ'
        have h_loc_4526 := scheme_data_compatible.compatible_tower_of_centers
          (SchemeGeometry.boundary_pullback_data T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) (T.stable_under_base_changed_endomorphism K f).scheme
            (base_field_fiber T K f) (E'.get ⟨j, h_le_5530⟩)
            (boundary_prefix_invariance T j hj K f E' h_le_5530 h_loc_24431))
          (L (SchemeGeometry.boundary_stage_1 ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530))
          (L (SchemeGeometry.boundary_stage_1 T j hj)) h_loc_20391
        rw [heq h_loc_18299, heq2 h_loc_10163, SchemeTowerOver.associated_tower_eq,
          SchemeTowerOver.associated_tower_eq]
        exact h_gt_5.scheme_morphism_compatibility T.scheme (T.stable_under_base_changed_endomorphism K f).scheme
          (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_le_5530⟩).subscheme
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_5530⟩).subschemeι
          (base_field_fiber T K f)
          (SchemeGeometry.boundary_pullback_data T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) (T.stable_under_base_changed_endomorphism K f).scheme
            (base_field_fiber T K f) (E'.get ⟨j, h_le_5530⟩)
            (boundary_prefix_invariance T j hj K f E' h_le_5530 h_loc_24431))
          ((SchemeGeometry.boundary_pullback_congr hbc T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) (T.stable_under_base_changed_endomorphism K f).scheme
            (base_field_fiber T K f) (E'.get ⟨j, h_le_5530⟩)
            (boundary_prefix_invariance T j hj K f E' h_le_5530 h_loc_24431)).flip)
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver
          (IdealSheafTowerWithProjections.compatible_tower_of_centers
            (L (SchemeGeometry.boundary_stage_1 ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530))).toSchemeTowerOver
          hpr h_loc_14774 h_loc_4526
      · exact absurd hZ' hZ2
    · have hZ' : SchemeGeometry.boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 ≠ ⊤ := by
        rw [hpre]
        exact SchemeGeometry.comap_ne_top_1 hbc (base_field_fiber T K f)
          (SchemeGeometry.boundary_ideal_sheaf T j hj) int_109
      rcases SchemeGeometry.boundary_component_of_normalized_gap_basis hres h_gt_5 L j ((T.stable_under_base_changed_endomorphism K f).with_boundary E')
          hV' h_le_5530 h_loc_12522 h_loc_14862 hcs' with ⟨hZ2, -⟩ | ⟨-, hb2, h_loc_14774, h_loc_10163, heq2⟩
      · exact absurd hZ2 hZ'
      · have h_loc_20391 := hei_109.normalized_gap_basis_step T hV hdim hO h_loc_16078 hj h_loc_10299 K f E' h_loc_14001
          h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 h_loc_14635 int_109 hpre
        have h_loc_4526 := scheme_data_compatible.compatible_tower_of_centers
          (SchemeGeometry.boundary_pullback_data T j hj (SchemeGeometry.boundary_ideal T j hj)
            (SchemeGeometry.boundary_at_index T j hj) (T.stable_under_base_changed_endomorphism K f).scheme
            (base_field_fiber T K f) (E'.get ⟨j, h_le_5530⟩)
            (boundary_prefix_invariance T j hj K f E' h_le_5530 h_loc_24431))
          (L (SchemeGeometry.boundary_stage ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530))
          (L (SchemeGeometry.boundary_stage T j hj)) h_loc_20391
        have key : scheme_data_compatible (base_field_fiber T K f)
            (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition
              ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530
              (SchemeGeometry.boundary_ideal ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530)
              (SchemeGeometry.boundary_at_index ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530)
              (L (SchemeGeometry.boundary_stage ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530))
              h_loc_14774).blowup_sequence_of_tower_with_centers
            (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
              (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)
              (L (SchemeGeometry.boundary_stage T j hj)) hpr).blowup_sequence_of_tower_with_centers :=
          h_gt_5.scheme_morphism_compatibility T.scheme (T.stable_under_base_changed_endomorphism K f).scheme
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_le_5530⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_5530⟩).subschemeι
            (base_field_fiber T K f)
            (SchemeGeometry.boundary_pullback_data T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) (T.stable_under_base_changed_endomorphism K f).scheme
              (base_field_fiber T K f) (E'.get ⟨j, h_le_5530⟩)
              (boundary_prefix_invariance T j hj K f E' h_le_5530 h_loc_24431))
            ((SchemeGeometry.boundary_pullback_congr hbc T j hj
              (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)
              (T.stable_under_base_changed_endomorphism K f).scheme (base_field_fiber T K f) (E'.get ⟨j, h_le_5530⟩)
              (boundary_prefix_invariance T j hj K f E' h_le_5530 h_loc_24431)).flip)
            (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage T j hj))).toSchemeTowerOver
            (IdealSheafTowerWithProjections.compatible_tower_of_centers
              (L (SchemeGeometry.boundary_stage ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j
                h_le_5530))).toSchemeTowerOver
            hpr h_loc_14774 h_loc_4526
        have hb2' : ideal_morphism_condition (𝟙 ((T.stable_under_base_changed_endomorphism K f).with_boundary E').scheme)
            (SchemeGeometry.boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530) := hb2
        rw [hpre] at hb2'
        rw [heq h_loc_18299, heq2 h_loc_10163, SchemeTowerOver.associated_tower_eq,
          SchemeTowerOver.associated_tower_eq,
          SchemeTowerOver.extend_tower_centers_congr hpre hb2 hb2'
            (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition
              ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530
              (SchemeGeometry.boundary_ideal ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530)
              (SchemeGeometry.boundary_at_index ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530)
              (L (SchemeGeometry.boundary_stage ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530)) h_loc_14774)]
        exact key.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb hb2'

theorem boundary_stage_induction (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u}) (h_arg_2791 : FiberIdealOrderLaws.{u}) (n : ℕ)
    (L : scheme_parameter_type.{u}) (j : ℕ) (hei_109 : BoundaryLocusEstimate n L j)
    (h_loc_8965 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      order_at_least_locus T.ideal T.mult ≠ ∅ → SchemeGeometry.boundary_component_condition hres L j T hV hj)
    (h_arg_12848 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.dim ≤ n → T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq → j < T.boundary.length →
      ∀ i, i < ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length →
        ((((scheme_data_of_resolution hres).iterate_scheme_data L j T).center i).support.carrier).Nonempty)
    (h_arg_11112 : ∀ (Y : Scheme.{u}) (s : BlowupSequence_1 Y),
      (∀ i, i < s.length → s.center i ≠ ⊤) → s.compatible_blowup_step.isomorphic_blowup_sequences s)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary)
    (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
    (h_le_52 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').dim ≤ n)
    (h_loc_12522 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').admissible_scheme_with_ideal)
    (h_loc_14862 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
    (h_le_5530 : j < E'.length) :
    compatible_blowup_sequences (base_field_fiber T K f)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).toBlowupSequence_1)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1) := by
  have hstrict := boundary_estimate_induction hres h_gt_5 hbc h_arg_2791 n L j hei_109 h_loc_8965
    T hV hdim hO h_loc_16078 hj K f E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530
  refine hstrict.compatible_blowup_step_1.finite_blowup_sequence_of_relation ?_
  refine h_arg_11112 _ _ ?_
  intro i hi
  exact (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
    (h_arg_12848 ((T.stable_under_base_changed_endomorphism K f).with_boundary E') hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 i hi)

end SchemeGeometry_7
