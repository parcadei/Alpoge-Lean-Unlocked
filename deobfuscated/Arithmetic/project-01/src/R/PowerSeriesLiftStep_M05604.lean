import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.NoetherianSchemeCondition_M87560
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

theorem power_series_lift_step (hres : scheme_resolution_property_3.{u})
    (L : scheme_parameter_type.{u}) (j : ℕ) (T : SchemeOverField.{u}) :
    (scheme_data_of_resolution hres).iterate_scheme_data L j T =
      SchemeGeometry.con_101 hres noetherian_scheme_condition T (fun S _ => L S) j := by
  rw [SpecializationInduction.iterate_scheme_data_eq]
  rfl

private theorem image_support_nonempty {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsClosedImmersion f) (J : X.IdealSheafData)
    (h : ((J.support : Set ↥X)).Nonempty) :
    (((ideal_sheaf_image_1 f J).support : Set ↥Y)).Nonempty := by
  have := hf
  obtain ⟨x, hx⟩ := h
  have hmem : x ∈ Set.range ⇑J.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hx
  obtain ⟨z, -⟩ := hmem
  refine ⟨(J.subschemeι ≫ f) z, ?_⟩
  rw [ideal_sheaf_image_eq_kernel, Scheme.Hom.support_ker]
  exact subset_closure (Set.mem_range_self z)

theorem SchemeGeometry.boundary_component_of_normalized_gap_basis (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (L : scheme_parameter_type.{u}) (j : ℕ) (T : SchemeOverField.{u})
    [IsNoetherian T.scheme]
    (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length) (hO : T.admissible_scheme_with_ideal)
    (hD : T.finite_type_ideal_condition hV.membership_eq)
    (hcs : order_at_least_locus T.ideal T.mult ≠ (∅ : Set ↥T.scheme)) :
    (SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ ∧
        ∃ hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers
            (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver.admissible_scheme_tower,
          ∃ h_arg_4096 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)
                (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr).SchemeTowerIdealConditions
              T.structure_morphism_to_spec T.ideal T.mult T.boundary,
            ∀ uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)
                (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr).SchemeTowerIdealConditions
              T.structure_morphism_to_spec T.ideal T.mult T.boundary,
              SchemeGeometry.con_101 hres noetherian_scheme_condition T (fun S _ => L S) j =
                ((SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                    (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)
                    (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr).ideal_sheaf_tower_of_centers
                  T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal) ∨
      (SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ ∧
        ∃ hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj),
          ∃ hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers
              (L (SchemeGeometry.boundary_stage T j hj))).toSchemeTowerOver.admissible_scheme_tower,
            ∃ h_arg_4096 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                  (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)
                  (L (SchemeGeometry.boundary_stage T j hj)) hpr)).SchemeTowerIdealConditions
                T.structure_morphism_to_spec T.ideal T.mult T.boundary,
              ∀ uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                  (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)
                  (L (SchemeGeometry.boundary_stage T j hj)) hpr)).SchemeTowerIdealConditions
                T.structure_morphism_to_spec T.ideal T.mult T.boundary,
                SchemeGeometry.con_101 hres noetherian_scheme_condition T (fun S _ => L S) j =
                  ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                      (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                        (SchemeGeometry.boundary_ideal T j hj)
                        (SchemeGeometry.boundary_at_index T j hj)
                        (L (SchemeGeometry.boundary_stage T j hj)) hpr)).ideal_sheaf_tower_of_centers
                    T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal) := by
  have h_loc_10299 : (order_at_least_locus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
  by_cases int_109 : SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤
  · have hvalid := h_gt_5.normalized_gap_reduction T hV hO hD j hj int_109
    have hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers
        (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver.admissible_scheme_tower :=
      h_gt_5.order_bound_eq (SchemeGeometry.boundary_stage_1 T j hj) hvalid hvalid.one_le_mult
        (L (SchemeGeometry.boundary_stage_1 T j hj))
    refine Or.inl ⟨int_109, hpr,
      h_gt_5.normalized_basis_local_condition T hV hO hD j hj int_109 hvalid
        (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr, ?_⟩
    intro uniform_intermediate_valuation_condition_1
    exact SchemeGeometry.resolution_of_nonempty_locus hres
      noetherian_scheme_condition T (fun S _ => L S) j hj hcs int_109
      ⟨h_gt_5.boundary_step_spec T hV h_loc_10299 j hj (SchemeGeometry.distinguished_ideal T)
        (SchemeGeometry.boundary_ideals T), inferInstance⟩ hpr uniform_intermediate_valuation_condition_1
  · have hb := h_gt_5.identity_boundary_condition T hV j hj
    have hvalid := h_gt_5.normalized_gap_basis_criterion_1 T hV hO hD j hj int_109
    have hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers
        (L (SchemeGeometry.boundary_stage T j hj))).toSchemeTowerOver.admissible_scheme_tower :=
      h_gt_5.order_bound_eq (SchemeGeometry.boundary_stage T j hj) hvalid hvalid.one_le_mult
        (L (SchemeGeometry.boundary_stage T j hj))
    refine Or.inr ⟨int_109, hb, hpr,
      h_gt_5.normalized_basis_ideal_condition T hV hO hD j hj int_109 hb hvalid
        (L (SchemeGeometry.boundary_stage T j hj)) hpr, ?_⟩
    intro uniform_intermediate_valuation_condition_1
    exact SchemeGeometry.boundary_of_nonempty_locus hres
      noetherian_scheme_condition T (fun S _ => L S) j hj hcs int_109 hb
      ⟨h_gt_5.boundary_step_spec T hV h_loc_10299 j hj (SchemeGeometry.boundary_ideal T j hj)
        (SchemeGeometry.boundary_at_index T j hj), inferInstance⟩ hpr uniform_intermediate_valuation_condition_1

theorem SchemeGeometry.resolution_of_dim_le (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O) (j : ℕ) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (hD : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length) :
    ∀ i < (SchemeGeometry.con_101 hres noetherian_scheme_condition T
        (fun S _ => L S) j).length,
      (((SchemeGeometry.con_101 hres noetherian_scheme_condition T
          (fun S _ => L S) j).center i).support :
        Set ↥((SchemeGeometry.con_101 hres noetherian_scheme_condition T
          (fun S _ => L S) j).extend_by_product i)).Nonempty := by
  have := SchemeGeometry.scheme_noetherian T hV
  by_cases hcs : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [SchemeGeometry.resolution_of_empty_order_locus hres noetherian_scheme_condition T
      (fun S _ => L S) j hj hcs]
    intro i hi
    rw [initial_tower_length] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · have h_loc_10299 : (order_at_least_locus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases SchemeGeometry.boundary_component_of_normalized_gap_basis hres h_gt_5 L j T hV hj hO hD hcs with
      ⟨int_109, hpr, uniform_intermediate_valuation_condition_1, heq⟩ | ⟨int_109, hb, hpr, uniform_intermediate_valuation_condition_1, heq⟩
    · have hvalid := h_gt_5.normalized_gap_reduction T hV hO hD j hj int_109
      have h_lt_278 : (SchemeGeometry.boundary_stage_1 T j hj).dim < n :=
        lt_of_lt_of_le (h_gt_5.boundary_step_spec T hV h_loc_10299 j hj
          (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)) hdim
      have hlen : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)
          (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr).length
          = (L (SchemeGeometry.boundary_stage_1 T j hj)).length := by
        have h := closed_immersion_center_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver
          hres noetherian_scheme_condition hpr
        calc (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
              (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)
              (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr).length
            = (IdealSheafTowerWithProjections.compatible_tower_of_centers
                (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver.length := h
          _ = (L (SchemeGeometry.boundary_stage_1 T j hj)).length :=
              IdealSheafTowerWithProjections.compatible_tower_length _
      rw [heq uniform_intermediate_valuation_condition_1]
      intro i hi
      rw [IdealSheafTowerWithProjections.induced_tower_length, SchemeTowerOver.ideal_tower_of_centers_length, hlen] at hi
      have h_exists_50 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
            (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)
            (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr).center i
          = ideal_sheaf_image_1 (tower_of_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
              (IdealSheafTowerWithProjections.compatible_tower_of_centers
                (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver
              hres noetherian_scheme_condition hpr i)
            ((L (SchemeGeometry.boundary_stage_1 T j hj)).center i) := by
        have h := center_component_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver
          hres noetherian_scheme_condition hpr i
        simp only [IdealSheafTowerWithProjections.compatible_tower_center] at h
        exact h
      simp only [IdealSheafTowerWithProjections.boundary_tower_center_eq, SchemeTowerOver.tower_of_centers_center, h_exists_50]
      exact image_support_nonempty _
        (closed_immersion_tower_centers (T.boundary.get ⟨j, hj⟩).subschemeι
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver
          hres noetherian_scheme_condition hpr i) _
        (hL.center_nonempty (SchemeGeometry.boundary_stage_1 T j hj) hvalid h_lt_278 i hi)
    · have hvalid := h_gt_5.normalized_gap_basis_criterion_1 T hV hO hD j hj int_109
      have h_lt_278 : (SchemeGeometry.boundary_stage T j hj).dim < n :=
        lt_of_lt_of_le (h_gt_5.boundary_step_spec T hV h_loc_10299 j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)) hdim
      have hlen : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)
          (L (SchemeGeometry.boundary_stage T j hj)) hpr).length
          = (L (SchemeGeometry.boundary_stage T j hj)).length := by
        have h := closed_immersion_center_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage T j hj))).toSchemeTowerOver
          hres noetherian_scheme_condition hpr
        calc (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
              (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)
              (L (SchemeGeometry.boundary_stage T j hj)) hpr).length
            = (IdealSheafTowerWithProjections.compatible_tower_of_centers
                (L (SchemeGeometry.boundary_stage T j hj))).toSchemeTowerOver.length := h
          _ = (L (SchemeGeometry.boundary_stage T j hj)).length :=
              IdealSheafTowerWithProjections.compatible_tower_length _
      rw [heq uniform_intermediate_valuation_condition_1]
      intro i hi
      rw [IdealSheafTowerWithProjections.induced_tower_length, SchemeTowerOver.ideal_tower_of_centers_length,
        SchemeTowerOver.extend_tower_length, hlen] at hi
      simp only [IdealSheafTowerWithProjections.boundary_tower_center_eq, SchemeTowerOver.tower_of_centers_center]
      cases i with
      | zero =>
        rw [SchemeTowerOver.extend_center_zero]
        refine Set.nonempty_iff_ne_empty.mpr ?_
        intro hE
        exact int_109 ((Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr hE)
      | succ k =>
        rw [SchemeTowerOver.extend_center_succ]
        have hk : k < (L (SchemeGeometry.boundary_stage T j hj)).length := Nat.lt_of_succ_lt_succ hi
        have h_exists_50 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
              (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)
              (L (SchemeGeometry.boundary_stage T j hj)) hpr).center k
            = ideal_sheaf_image_1 (tower_of_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
                (IdealSheafTowerWithProjections.compatible_tower_of_centers
                  (L (SchemeGeometry.boundary_stage T j hj))).toSchemeTowerOver
                hres noetherian_scheme_condition hpr k)
              ((L (SchemeGeometry.boundary_stage T j hj)).center k) := by
          have h := center_component_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
            (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage T j hj))).toSchemeTowerOver
            hres noetherian_scheme_condition hpr k
          simp only [IdealSheafTowerWithProjections.compatible_tower_center] at h
          exact h
        rw [h_exists_50]
        exact image_support_nonempty _
          (closed_immersion_tower_centers (T.boundary.get ⟨j, hj⟩).subschemeι
            (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage T j hj))).toSchemeTowerOver
            hres noetherian_scheme_condition hpr k) _
          (hL.center_nonempty (SchemeGeometry.boundary_stage T j hj) hvalid h_lt_278 k hk)

theorem SchemeGeometry.boundary_entry_reduction (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (n : ℕ) (L : scheme_parameter_type.{u}) (j : ℕ) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (hD : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length) :
    ∀ i ≤ (SchemeGeometry.con_101 hres noetherian_scheme_condition T (fun S _ => L S) j).length,
      ∀ x : ↥((SchemeGeometry.con_101 hres noetherian_scheme_condition T
          (fun S _ => L S) j).extend_by_product i),
        ideal_order_at ((SchemeGeometry.con_101 hres noetherian_scheme_condition T
          (fun S _ => L S) j).ideal i) x ≤ (T.mult : ℕ∞) := by
  have := SchemeGeometry.scheme_noetherian T hV
  by_cases hcs : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [SchemeGeometry.resolution_of_empty_order_locus hres noetherian_scheme_condition T
      (fun S _ => L S) j hj hcs]
    intro i hi x
    rw [initial_tower_length] at hi
    have mul_vec_mem_kernel : i = 0 := Nat.le_zero.mp hi
    subst mul_vec_mem_kernel
    have local_valuation_transfer_of_variable_family : (ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary).ideal 0
        = T.ideal := by
      rw [IdealBoundarySequence.eq_zero_of_pderiv_closed]
      exact Scheme.IdealSheafData.comap_id _
    rw [local_valuation_transfer_of_variable_family]
    exact (T.order_bound_iff.mp hO) x
  · rcases SchemeGeometry.boundary_component_of_normalized_gap_basis hres h_gt_5 L j T hV hj hO hD hcs with
      ⟨int_109, hpr, uniform_intermediate_valuation_condition_1, heq⟩ | ⟨int_109, hb, hpr, uniform_intermediate_valuation_condition_1, heq⟩
    · have hvalid := h_gt_5.normalized_gap_reduction T hV hO hD j hj int_109
      have hlen : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)
          (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr).length
          = (L (SchemeGeometry.boundary_stage_1 T j hj)).length := by
        have h := closed_immersion_center_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver
          hres noetherian_scheme_condition hpr
        calc (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
              (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)
              (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr).length
            = (IdealSheafTowerWithProjections.compatible_tower_of_centers
                (L (SchemeGeometry.boundary_stage_1 T j hj))).toSchemeTowerOver.length := h
          _ = (L (SchemeGeometry.boundary_stage_1 T j hj)).length :=
              IdealSheafTowerWithProjections.compatible_tower_length _
      rw [heq uniform_intermediate_valuation_condition_1]
      intro i hi x
      rw [IdealSheafTowerWithProjections.induced_tower_length, SchemeTowerOver.ideal_tower_of_centers_length, hlen] at hi
      simp only [IdealSheafTowerWithProjections.boundary_tower_ideal_eq, SchemeTowerOver.tower_ideal_eq_transform]
      exact h_gt_5.normalized_basis_chart_condition T hV hO hD j hj int_109 hvalid
        (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr i hi x
    · have hvalid := h_gt_5.normalized_gap_basis_criterion_1 T hV hO hD j hj int_109
      have hlen : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)
          (L (SchemeGeometry.boundary_stage T j hj)) hpr).length
          = (L (SchemeGeometry.boundary_stage T j hj)).length := by
        have h := closed_immersion_center_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (L (SchemeGeometry.boundary_stage T j hj))).toSchemeTowerOver
          hres noetherian_scheme_condition hpr
        calc (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
              (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)
              (L (SchemeGeometry.boundary_stage T j hj)) hpr).length
            = (IdealSheafTowerWithProjections.compatible_tower_of_centers
                (L (SchemeGeometry.boundary_stage T j hj))).toSchemeTowerOver.length := h
          _ = (L (SchemeGeometry.boundary_stage T j hj)).length :=
              IdealSheafTowerWithProjections.compatible_tower_length _
      rw [heq uniform_intermediate_valuation_condition_1]
      intro i hi x
      rw [IdealSheafTowerWithProjections.induced_tower_length, SchemeTowerOver.ideal_tower_of_centers_length,
        SchemeTowerOver.extend_tower_length, hlen] at hi
      simp only [IdealSheafTowerWithProjections.boundary_tower_ideal_eq, SchemeTowerOver.tower_ideal_eq_transform]
      exact h_gt_5.normalized_basis_boundary_condition T hV hO hD j hj int_109 hb hvalid
        (L (SchemeGeometry.boundary_stage T j hj)) hpr i hi x

theorem resolution_at_boundary_component (hres : scheme_resolution_property_3.{u})
    (n : ℕ) (L : scheme_parameter_type.{u}) (j : ℕ) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (h_arg_1931 : T.dim ≤ n) (h_arg_1747 : T.admissible_scheme_with_ideal)
    (h_arg_7859 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
    (hcs : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length = 0 := by
  rw [power_series_lift_step,
    SchemeGeometry.resolution_of_empty_order_locus hres noetherian_scheme_condition T
      (fun S _ => L S) j hj hcs]
  exact initial_tower_length T.structure_morphism_to_spec T.ideal T.mult T.boundary

theorem normalized_gap_basis_reduction (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O) (j : ℕ) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (hD : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length) :
    ∀ i < ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length,
      ((((scheme_data_of_resolution hres).iterate_scheme_data L j T).center i).support :
        Set ↥(((scheme_data_of_resolution hres).iterate_scheme_data L j T).extend_by_product i)).Nonempty := by
  rw [power_series_lift_step]
  exact SchemeGeometry.resolution_of_dim_le hres h_gt_5 n L O hL j T hV hdim hO hD hj

theorem boundary_entry_specialization (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (n : ℕ) (L : scheme_parameter_type.{u}) (j : ℕ) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (hD : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length) :
    ∀ i ≤ ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length,
      ∀ x : ↥(((scheme_data_of_resolution hres).iterate_scheme_data L j T).extend_by_product i),
        ideal_order_at (((scheme_data_of_resolution hres).iterate_scheme_data L j T).ideal i) x ≤ (T.mult : ℕ∞) := by
  rw [power_series_lift_step]
  exact SchemeGeometry.boundary_entry_reduction hres h_gt_5 n L j T hV hdim hO hD hj

end SchemeGeometry_7

end
