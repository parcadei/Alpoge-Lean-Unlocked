import Mathlib
import R.SchemeResolutionProperty_M25534
import R.EtaleCoordinateChart_M97060
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryOpennessCriterion_M48496
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.CubicSplittingHeightTransfer_M17238
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem component_kernel_comap_aux {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support) :
    AlgebraicGeometry.Scheme.Hom.ker (tower_of_center_compatibility ι s hres hno center_eq_comap_1 0) =
      (AlgebraicGeometry.Scheme.Hom.ker ι).comap
        (lift_closed_immersion_tower ι s hres hno center_eq_comap_1).isoZero.hom := by
  have h1 : tower_of_center_compatibility ι s hres hno center_eq_comap_1 0 = s.isoZero.hom ≫ ι :=
    component_kernel_comap ι s hres hno center_eq_comap_1
  have h2 : (AlgebraicGeometry.Scheme.Hom.ker ι).comap
      (lift_closed_immersion_tower ι s hres hno center_eq_comap_1).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker ι := by
    rw [closed_immersion_center_compatibility]
    exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  rw [h1, h2]
  exact Scheme.Hom.ker_comp_of_isIso s.isoZero.hom ι

private theorem closed_immersion_center_components {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι) :
    ∀ t : ℕ, t ≤ s.length →
      ∀ h_loc_6798 : j < ((lift_closed_immersion_tower ι s hres hno center_eq_comap_1).transform_ideal_list_2 E t).length,
        AlgebraicGeometry.Scheme.Hom.ker (tower_of_center_compatibility ι s hres hno center_eq_comap_1 t) =
          ((lift_closed_immersion_tower ι s hres hno center_eq_comap_1).transform_ideal_list_2 E t).get ⟨j, h_loc_6798⟩ := by
  intro t
  induction t with
  | zero =>
      intro _ h_loc_6798
      simp only [List.get_eq_getElem] at hE ⊢
      rw [component_kernel_comap_aux]
      simp only [SchemeTowerOver.transform_list_zero, List.getElem_map, hE]
  | succ n ih =>
      intro hn h_loc_6798
      have hn' : n < s.length := hn
      have hjn : j < ((lift_closed_immersion_tower ι s hres hno center_eq_comap_1).transform_ideal_list_2 E n).length := by
        rw [SchemeTowerOver.length_transform_ideal_list]; omega
      rw [closed_immersion_tower_comparison ι s hres hno center_eq_comap_1 n hn', ih (le_of_lt hn') hjn]
      simp only [List.get_eq_getElem, SchemeTowerOver.boundary_succ]
      rw [List.getElem_append_left (by simpa using hjn), List.getElem_map]

theorem closed_immersion_center_avoidance {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι)
    (t : ℕ) (ht : t ≤ s.length)
    (h_loc_6798 : j < ((lift_closed_immersion_tower ι s hres hno center_eq_comap_1).transform_ideal_list_2 E t).length) :
    AlgebraicGeometry.Scheme.Hom.ker (tower_of_center_compatibility ι s hres hno center_eq_comap_1 t) =
      ((lift_closed_immersion_tower ι s hres hno center_eq_comap_1).transform_ideal_list_2 E t).get ⟨j, h_loc_6798⟩ :=
  closed_immersion_center_components ι s hres hno center_eq_comap_1 E j hj hE t ht h_loc_6798

namespace SchemeGeometry

variable (hres : scheme_resolution_property_3.{u}) (hno : noetherian_of_ideal_morphism_condition.{u})

theorem boundary_specialization_of_step (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (boundary_resolution_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr 0) =
      (T.boundary.get ⟨j, hj⟩).comap (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).isoZero.hom := by
  have h0 := component_kernel_comap_aux (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  exact h0

theorem boundary_resolution_kernel (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr 0) =
      ((T.boundary.get ⟨j, hj⟩).comap
          (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).isoZero.hom).comap
        ((boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).transition_map 0) := by
  have h0 := component_kernel_comap_aux (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  have hA : (T.boundary.get ⟨j, hj⟩).comap
      (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  have hB : (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).transition_map 0
      = (lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
          (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr).isoZero.hom := by
    rw [IdealSheafTowerWithProjections.boundary_tower_transition_eq, SchemeTowerOver.ideal_tower_map_eq,
      SchemeTowerOver.extend_tower_map_zero]
    exact rfl
  rw [hA, hB]
  exact h0

theorem admissible_boundary_stage (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (h_arg_1385 : T.admissible_scheme_with_ideal) (h_arg_4828 : T.finite_type_ideal_condition hV.membership_eq)
    (j : ℕ) (hj : j < T.boundary.length) (h_arg_14390 : boundary_ideal_sheaf T j hj = ⊤)
    (h_arg_9165 : (boundary_stage_1 T j hj).theta_value_entry_nonvanishing)
    [AlgebraicGeometry.IsNoetherian T.scheme] (s : (boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (t : ℕ) (ht : t ≤ s.length) :
    ideal_sheaf_over_field_condition ((boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).boundary_structure_morphism t)
      (AlgebraicGeometry.Scheme.Hom.ker
        (boundary_resolution_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr t)) := by
  have h_loc_6798 : j < ((lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr).transform_ideal_list_2 T.boundary t).length := by
    rw [SchemeTowerOver.length_transform_ideal_list]; omega
  have htS : t ≤ (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.length := by
    rw [IdealSheafTowerWithProjections.compatible_tower_length]; exact ht
  have exists_det_difference_representation : AlgebraicGeometry.Scheme.Hom.ker
      (tower_of_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr t) =
      ((lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr).transform_ideal_list_2 T.boundary t).get
          ⟨j, h_loc_6798⟩ :=
    closed_immersion_center_avoidance (T.boundary.get ⟨j, hj⟩).subschemeι
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr T.boundary j hj
      (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _).symm t htS h_loc_6798
  have noe_100 : (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).boundary t =
      (lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr).transform_ideal_list_2 T.boundary t := by
    rw [IdealSheafTowerWithProjections.boundary_tower_of_maximal_boundary, SchemeTowerOver.tower_of_centers_boundary]
    exact rfl
  have mat_106 : (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).length =
      s.toBlowupSequence_1.length := by
    have hh := closed_immersion_center_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr
    rw [IdealSheafTowerWithProjections.compatible_tower_length] at hh
    exact hh
  have h_le_1053 : t ≤ (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).toBlowupSequence_1.length := by
    rw [IdealSheafTowerWithProjections.induced_tower_length, SchemeTowerOver.ideal_tower_of_centers_length, mat_106]
    exact ht
  have h_loc_23664 := IdealBoundarySequence.boundary_over_field_at_stage scheme_ideal_principle hV
    (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1) t h_le_1053
  have key : AlgebraicGeometry.Scheme.Hom.ker
      (tower_of_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr t) ∈
      (lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr).transform_ideal_list_2 T.boundary t := by
    rw [exists_det_difference_representation]
    exact List.getElem_mem _
  have grading_compatibility_of_conjugation : AlgebraicGeometry.Scheme.Hom.ker
      (tower_of_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr t) ∈
      (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).boundary t := by
    rw [noe_100]
    exact key
  exact ((boundary_condition_iff _ _).mp h_loc_23664).1 _ grading_compatibility_of_conjugation

end SchemeGeometry

end SchemeGeometry_7

end
