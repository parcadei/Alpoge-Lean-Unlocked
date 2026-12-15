import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.SmoothCompOfCenterCondition_M40120
import R.TransformBoundaryLength_M82921
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.IterateIdealSheafAffine_M74765
import R.MapComapClosedImmersion_M18840
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KerLeOfFactorization_M93728
import R.BoundaryStepMapEqComp_M40691
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.OrderLocusSubsetOfPowLe_M14553
import R.IdealSheafSupApply_M27474
import R.BoundaryResolutionData_M68970
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.IsNoetherianExtendByProduct_M45126
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

theorem resolution_of_replaced_boundary (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) :
    boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t := by
  show (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj (t + 1) ≫ T.structure_morphism_to_spec =
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structure_morphism_to_spec)
  rw [SchemeTowerOver.proj_succ, Category.assoc]

theorem boundary_replacement_sequence (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)) :=
  closed_immersion_tower_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr t ht

namespace BoundaryResolutionData

private theorem h_arg_2292.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (M : List β) (L : List α) (i : ℕ) (hi : i < L.length)
    (h : i < (L.map f ++ M).length) :
    (L.map f ++ M)[i]'h = f (L[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

theorem resolution_step_of_smooth {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower} {t : ℕ}
    (h_loc_4811 : BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr t)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (hlift : boundary_resolution_condition_2.{u})
    (ht : t < s.length) :
    BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr (t + 1) := by
  have hlen : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    replace_boundary_sequence_1 hres hno T j hj I₀ E₀ s hpr
  have ideal_condition_of_lt_length : ideal_morphism_condition ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t) :=
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).boundary_lt_eq t (by rw [hlen]; exact ht)
  have h_loc_18824 : AlgebraicGeometry.IsNoetherian
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    boundary_replacement_tower hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have h_loc_5879 : TopologicalSpace.NoetherianSpace
      ↥((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have h_loc_4692 : AlgebraicGeometry.IsLocallyNoetherian
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have h_loc_25191 : AlgebraicGeometry.IsNoetherian
      ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.obj (t + 1)) :=
    IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV s (t + 1) (by omega)
  have h_loc_4163 : AlgebraicGeometry.IsLocallyNoetherian
      ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.obj (t + 1)) := inferInstance
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
    h_loc_4811.smooth_structure_morphism_1
  have h_loc_19049 : boundary_resolution_condition (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) :=
    h_loc_4811.boundary_component_resolution hlift ht
  have h_loc_9160 : boundary_resolution_condition (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ::
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) :=
    h_loc_4811.boundary_resolution_char_zero hlift ht
  have h_le_3328 : Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ≤
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t :=
    replace_boundary_tower hres hno T j hj I₀ E₀ s hpr t
  have h_loc_16198 : Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)) :=
    boundary_replacement_sequence hres hno T j hj I₀ E₀ s hpr t ht
  have hps : boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t :=
    resolution_of_replaced_boundary hres hno T j hj I₀ E₀ s hpr t
  have h_loc_15101 : AlgebraicGeometry.Smooth
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_comp_of_center_condition h_loc_19049 ideal_condition_of_lt_length
  have h_loc_10074 : AlgebraicGeometry.Smooth
      (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hps]; exact h_loc_15101
  have h_loc_16006 : ideal_sheaves_over_field (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (t + 1)) := by
    rw [hps, SchemeTowerOver.boundary_succ]
    exact boundary_resolution_blowup_step
      (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) ideal_condition_of_lt_length h_loc_4811.scheme_ideal_condition_1 h_loc_19049
  have h_lt_623 : j < ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).length := h_loc_4811.scheme_bound
  have hidx : j < ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (t + 1)).length := by
    have h1 : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).length = E₀.length + t :=
      SchemeTowerOver.length_transform_ideal_list _ _ _
    have h2 : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (t + 1)).length
        = E₀.length + (t + 1) := SchemeTowerOver.length_transform_ideal_list _ _ _
    omega
  have h_loc_15468 : j < (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).map
      (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t))).length := by
    rw [List.length_map]; exact h_lt_623
  have hj2 : j < ((((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).map
        (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t))) ++
      [pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)]).length := by
    rw [List.length_append]
    omega
  have h_loc_13102 : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (t + 1))[j]'hidx =
      Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [h_loc_16198, ← h_loc_4811.resolved_boundary_entry_eq]
    refine (List.getElem_of_eq
      (SchemeTowerOver.boundary_succ (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr) E₀ t) hidx).trans ?_
    exact h_arg_2292
      (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t))
      [pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)]
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) j h_lt_623 hj2
  have center_eq_comap_1 : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).comap
      (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
    rw [boundary_resolution_of_noetherian hres hno T j hj I₀ E₀ s hpr t]
    exact map_comap_closed_immersion
      (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) (s.center t)
  have hA : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (t + 1)).eraseIdx j =
      List.map (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t))
        (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) ++
        [pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)] := by
    rw [SchemeTowerOver.boundary_succ, List.eraseIdx_append_of_lt_length h_loc_15468, List.eraseIdx_map]
  have hB := transform_closed_immersion_compatibility
    (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
    (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)
    (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1))
    (s.transition_map t)
    (boundary_step_map_eq_comp hres hno T j hj I₀ E₀ s hpr t) h_loc_16198
    (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) h_loc_9160 h_le_3328 ideal_condition_of_lt_length
  have h_loc_13628 : List.map
      (fun D => D.comap (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1)))
      (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (t + 1)).eraseIdx j) =
      s.boundary (t + 1) := by
    rw [hA, hB, h_loc_4811.comap_boundary_ideals, center_eq_comap_1]
    exact (s.local_index_lt t ht).symm
  have h_le_1590 : ∀ l, l ≤ T.mult →
      resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t ≤
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
    fun l hl => h_loc_4811.boundary_stage_resolution_aux h_loc_19390 hm hV hlift ht l hl
  have hK' : ∀ l, l ≤ T.mult →
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
          resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l (t + 1) =
        (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t) := fun l hl =>
    SchemeTowerOver.ideal_transform_comparison (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr)
      (iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec l I₀) (T.mult - l) t
      (h_loc_4811.boundary_resolution_ideal h_loc_19390 hm hV hlift ht l hl)
  refine ⟨?_, hidx, ?_, h_loc_13628, h_loc_16006, h_loc_13102, h_loc_10074⟩
  · intro l hl i hi
    by_cases exists_strip_exp_power : i < t
    · exact h_loc_4811.multiplicity_condition_1 l hl i exists_strip_exp_power
    · have h_loc_7060 : i = t := by omega
      rw [h_loc_7060]
      exact h_loc_4811.boundary_resolution_ideal       h_loc_19390 hm hV hlift ht l hl
  · intro h_arg_5610 h_arg_7758 n hn
    have h_loc_647 : AlgebraicGeometry.Smooth
        (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1)) := h_arg_5610
    have h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType
        (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1)) := h_arg_7758
    have hest : ∀ m, m < T.mult →
        iterate_ideal_sheaf_1 T.base (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) m
            (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l ≤ m, iterate_ideal_sheaf T.base
            (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)) (m - l)
            (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m hm'
      rw [resolved_boundary_ideal_zero_eq_transform]
      exact h_loc_4811.valuation_bound_of_log_derivative m hm'
    have key := transform_boundary_pullback
      T.base (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t))
      (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j)
      h_loc_9160 h_le_3328 ideal_condition_of_lt_length T.mult
      (fun l => resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t) h_le_1590 hest
      (fun l => resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have h0 : iterate_ideal_sheaf_1 T.base
          (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult (t + 1)) =
        iterate_ideal_sheaf_1 T.base
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
            boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) n
          (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr 0 (t + 1)) := by
      rw [resolved_boundary_ideal_zero_eq_transform]
      exact iterate_ideal_congr
        (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1))
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
          boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) hps n _
    have h1 : (⨆ l ≤ n, iterate_ideal_sheaf T.base
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
            boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
          (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
            ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
            (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t))) (n - l)
          (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l (t + 1))) =
        ⨆ l ≤ n, iterate_ideal_sheaf T.base
          (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1))
          (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1))) (n - l)
          (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      rw [h_loc_16198]
      exact iSup_congr fun l => iSup_congr fun _ =>
        ideal_transform_congr_base
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
            boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
          (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1)) hps.symm _ _ _
    exact le_trans (le_of_eq h0) (le_trans key (le_of_eq h1))

end BoundaryResolutionData

end SchemeGeometry

end SchemeGeometry_7

end
