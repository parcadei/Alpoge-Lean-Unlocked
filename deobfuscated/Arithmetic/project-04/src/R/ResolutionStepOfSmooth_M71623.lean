import Mathlib
import R.SchemeResolutionProperty_M25534
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.SmoothCompOfCenterCondition_M40120
import R.TransformBoundaryLength_M82921
import R.OpenLePreimageTop_M26590
import R.IterateIdealSheafAffine_M74765
import R.MapComapClosedImmersion_M18840
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KerLeOfFactorization_M93728
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.OrderLocusSubsetOfPowLe_M14553
import R.BoundaryComponentResolution_M19742
import R.IdealSheafSupApply_M27474
import R.BoundaryResolutionData_M68970
import R.ResolutionStepOfSmooth_M77064
import R.LocalSqErrorCutoffEstimate_M53264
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

namespace BoundaryComponentResolution

private theorem get_eq_of_map {α β : Type*} (f : α → β) (L : List α) (matrix_height_and_paired_bounds : List β)
    (L' : List β) (hL : L' = L.map f ++ matrix_height_and_paired_bounds) (i : ℕ) (hi : i < L.length) (hi' : i < L'.length) :
    L'[i]'hi' = f (L[i]'hi) := by
  subst hL
  have h1 : i < (L.map f).length := by simpa using hi
  rw [List.getElem_append_left h1, List.getElem_map]

theorem resolution_step_of_smooth {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower}
    {U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens} {t : ℕ}
    (hinv : BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (hlift : boundary_resolution_condition_2.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
    (ht : t < s.length) :
    BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ (t + 1) := by
  have h_loc_20336 : AlgebraicGeometry.Smooth (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structure_morphism_1
  have h_loc_18819 : AlgebraicGeometry.IsNoetherian ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t) :=
    boundary_replacement_tower hres hno T j hj I₀ E₀ s hpr t (by omega)
  have h_loc_18824 : AlgebraicGeometry.IsNoetherian ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    boundary_replacement_tower hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have h_loc_25191 : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence_1.extend_by_product (t + 1)) :=
    IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV s (t + 1) (by omega)
  have h_mem_1729 : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence_1.extend_by_product t) :=
    IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV s t (by omega)
  have hci : AlgebraicGeometry.IsClosedImmersion
      (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    closed_immersion_clopen_stage T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have h_loc_23246 : AlgebraicGeometry.IsClosedImmersion
      (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) :=
    closed_immersion_clopen_stage T j hj I₀ E₀ s hres hno hpr U₀ hU (t + 1)
  have htd : t < (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).length := by
    rw [replace_boundary_sequence_1]; exact ht
  have hπ := (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).boundary_lt_eq t htd
  have h_mem_1333 := replaced_boundary_resolution hres hno T j hj I₀ E₀ s hpr U₀ hU hm hsupp t ht
  have h_loc_2204 := hinv.boundary_resolution_char_zero hlift hm hV hU hsupp ht
  have h_loc_19049 := hinv.boundary_component_resolution hlift hm hV hU hsupp ht
  have h_loc_19240 : AlgebraicGeometry.Smooth
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_comp_of_center_condition h_loc_2204 hπ
  have hps : boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t :=
    resolution_of_replaced_boundary hres hno T j hj I₀ E₀ s hpr t
  have h_loc_4434 : Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)) :=
    boundary_step_restriction T j hj I₀ E₀ s hres hno hpr U₀ hU t ht
  have hidx : j < ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (t + 1)).length := by
    have h := hinv.scheme_bound
    rw [SchemeTowerOver.length_transform_ideal_list] at h ⊢
    omega
  refine ⟨?_, hidx, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
    · exact hinv.multiplicity_condition_1 l hl i h
    · subst h
      exact hinv.boundary_resolution_ideal h_loc_19390 hm hV hlift hU hsupp ht l hl
  · intro h_arg_7758 n hn
    have hest : ∀ m, m < T.mult →
        iterate_ideal_sheaf_1 T.base (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) m
            (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l, ⨆ _ : l ≤ m, iterate_ideal_sheaf T.base
            (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)) (m - l)
            (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m h_lt_1267
      rw [resolved_boundary_ideal_zero_eq_transform]
      exact hinv.valuation_bound_of_log_derivative m h_lt_1267
    have hK : ∀ l, l ≤ T.mult →
        resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t ≤
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := fun l hl =>
      hinv.boundary_stage_resolution_aux h_loc_19390 hm hV hlift hU hsupp ht l hl
    have hK' : ∀ l, l ≤ T.mult →
        pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
              ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
            resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l (t + 1) =
          (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t).comap
            ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t) := by
      intro l hl
      exact SchemeTowerOver.ideal_transform_comparison _ _ _ _
        (hinv.boundary_resolution_ideal h_loc_19390 hm hV hlift hU hsupp ht l hl)
    have hqc : AlgebraicGeometry.QuasiCompact
        (ideal_subscheme_inclusion ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
          (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))) :=
      SchemeGeometry_7.quasi_compact_ideal_inclusion _ _ _
    have key := transform_boundary_pullback
      T.base (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) h_loc_2204 h_mem_1333 hπ T.mult
      (fun l => resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t) hK hest
      (fun l => resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have e1 : iterate_ideal_sheaf_1 T.base (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult (t + 1)) =
        iterate_ideal_sheaf_1 T.base
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
            boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) n
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult (t + 1)) :=
      iterate_ideal_congr _ _ hps _ _
    have e2 : ∀ l : ℕ,
        iterate_ideal_sheaf T.base (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr (t + 1))
            (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))) (n - l)
            (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l (t + 1)) =
          iterate_ideal_sheaf T.base
            ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
              boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
            (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
              ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
              (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))) (n - l)
            (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      intro l
      rw [h_loc_4434]
      exact ideal_transform_congr_base _ _ hps _ _ _
    rw [e1]
    simp only [e2]
    have h0 : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult (t + 1) =
        resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr 0 (t + 1) :=
      (resolved_boundary_ideal_zero_eq_transform hres hno T j hj I₀ E₀ s hpr (t + 1)).symm
    rw [h0]
    exact key
  · have hbs := SchemeTowerOver.boundary_succ (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr) E₀ t
    have hlen : j < (List.map (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t))
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t)).length := by
      simpa using hinv.scheme_bound
    have h_loc_21037 : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).comap
        (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) =
        (s.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι := by
      rw [clopen_stage_support T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht]
      exact map_comap_closed_immersion _ _
    rw [hbs, List.eraseIdx_append_of_lt_length hlen _, List.eraseIdx_map,
      transform_closed_immersion_compatibility (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
        (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)
        (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))
        (local_stage_transition T j hj I₀ E₀ s U₀ t)
        (resolve_boundary_step_comm T j hj I₀ E₀ s hres hno hpr U₀ t) h_loc_4434
        (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) h_loc_2204 h_mem_1333 hπ,
      stage_open_boundary T j hj I₀ E₀ s U₀ hV t ht, h_loc_21037]
    refine transform_list_map_append_congr _ ?_ _ _ _ hinv.comap_boundary_ideals
    exact SchemeGeometry_7.transform_top_1 _ _
  · rw [hps, SchemeTowerOver.boundary_succ]
    exact boundary_resolution_blowup_step _ _ _ _ hπ hinv.scheme_ideal_condition_1 h_loc_19049
  · rw [h_loc_4434, ← hinv.resolved_boundary_entry_eq]
    exact get_eq_of_map
      (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t))
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t)
      [pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)]
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (t + 1))
      (SchemeTowerOver.boundary_succ _ E₀ t) j hinv.scheme_bound hidx
  · rw [hps]
    exact h_loc_19240

end BoundaryComponentResolution

end SchemeGeometry

end SchemeGeometry_7

end
