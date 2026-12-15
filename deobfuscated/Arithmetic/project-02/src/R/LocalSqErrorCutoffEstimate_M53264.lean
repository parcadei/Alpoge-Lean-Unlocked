import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.CompAppTopApply_M28711
import R.EtaleCoordinateChart_M97060
import R.SmoothChartLift_M09307
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.RestrictPullbackEqStratumIdeal_M20857
import R.BoundaryStepMapEqComp_M40691
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.OrderLocusSubsetOfPowLe_M14553
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

variable (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)

def local_sq_error_cutoff_estimate (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) :
    (t : ℕ) → (s.toBlowupSequence_1.extend_by_product t).Opens
  | 0 => U₀
  | t + 1 => s.toBlowupSequence_1.transition_map t ⁻¹ᵁ local_sq_error_cutoff_estimate U₀ t

@[simp]
theorem tower_open_zero (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) :
    local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ 0 = U₀ := rfl

theorem stage_open_le_preimage (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) (t : ℕ) :
    local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1) =
      s.toBlowupSequence_1.transition_map t ⁻¹ᵁ local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t := rfl

def local_stage_transition (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) (t : ℕ) :
    (↑(local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)) : Scheme.{u}) ⟶
      (↑(local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t) : Scheme.{u}) :=
  s.toBlowupSequence_1.transition_map t ∣_ local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t

theorem stage_open_transition (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) (t : ℕ) :
    local_stage_transition T j hj I₀ E₀ s U₀ t ≫ (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι =
      (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toBlowupSequence_1.transition_map t :=
  AlgebraicGeometry.morphismRestrict_ι (s.toBlowupSequence_1.transition_map t)
    (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t)

theorem boundary_stage_locus_1 (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))) (t : ℕ) :
    IsClosed ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSequence_1.extend_by_product t))) := by
  induction t with
  | zero => exact hU
  | succ n ih =>
      have hV : IsOpen ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ n : Set ↥(s.toBlowupSequence_1.extend_by_product n))ᶜ) :=
        ih.isOpen_compl
      have h2 : IsOpen
          (((s.toBlowupSequence_1.transition_map n ⁻¹ᵁ
              (⟨(local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ n : Set ↥(s.toBlowupSequence_1.extend_by_product n))ᶜ, hV⟩ :
                (s.toBlowupSequence_1.extend_by_product n).Opens)) : (s.toBlowupSequence_1.extend_by_product (n + 1)).Opens) :
            Set ↥(s.toBlowupSequence_1.extend_by_product (n + 1))) :=
        TopologicalSpace.Opens.isOpen _
      have pri_108 : IsOpen ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (n + 1) :
          Set ↥(s.toBlowupSequence_1.extend_by_product (n + 1)))ᶜ) := h2
      exact isOpen_compl_iff.mp pri_108

theorem restricted_boundary_morphism (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (t : ℕ) (ht : t ≤ s.toBlowupSequence_1.length) :
    AlgebraicGeometry.Smooth ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι ≫ s.boundary_structure_morphism t) := by
  have : AlgebraicGeometry.Smooth (s.boundary_structure_morphism t) :=
    IdealBoundarySequence.smooth_boundary_morphism scheme_ideal_principle hV s t ht
  infer_instance

theorem center_support_subset_order_locus (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (_hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (t : ℕ) (ht : t < s.toBlowupSequence_1.length) :
    (((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι).support : Set _) ⊆
      order_at_least_locus ((s.ideal t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) T.mult := by
  intro y hy
  have hy0 : y ∈ ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι).support := hy
  have hy1 : (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι.base y ∈ (s.toBlowupSequence_1.center t).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy0
    exact hy0
  have hy2 : (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι.base y ∈
      ((s.toBlowupSequence_1.center t).support : Set ↥(s.toBlowupSequence_1.extend_by_product t)) := hy1
  have hc : (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι.base y ∈ order_at_least_locus (s.ideal t) T.mult :=
    s.invariant_boundary_lt_eq t ht hy2
  have h_loc_11950 : (T.mult : ℕ∞) ≤
      ideal_order_at (s.ideal t) ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι.base y) :=
    (mem_order_at_least_locus _ _ _).1 hc
  refine (mem_order_at_least_locus _ _ _).2 ?_
  rw [ideal_order_open_immersion]
  exact h_loc_11950

theorem restricted_boundary_center (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (t : ℕ) (ht : t < s.toBlowupSequence_1.length) :
    boundary_resolution_condition ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι ≫ s.boundary_structure_morphism t)
      ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) := by
  have : AlgebraicGeometry.Smooth (s.boundary_structure_morphism t) :=
    IdealBoundarySequence.smooth_boundary_morphism scheme_ideal_principle hV s t (le_of_lt ht)
  have h_loc_11651 : boundary_resolution_condition (s.boundary_structure_morphism t) (s.toBlowupSequence_1.center t) (s.boundary t) := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact s.boundary_open_subscheme_property t ht
  exact ideal_condition_smooth_pullback (s.boundary_structure_morphism t) (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι
    (s.toBlowupSequence_1.center t) (s.boundary t) h_loc_11651

theorem stage_open_boundary (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (t : ℕ) (ht : t < s.toBlowupSequence_1.length) :
    List.map (fun D => D.comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι) (s.boundary (t + 1)) =
      List.map
          (transform_ideal_sheaf (local_stage_transition T j hj I₀ E₀ s U₀ t)
            ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι))
          (List.map (fun D => D.comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) ++
        [pullback_ideal_sheaf (local_stage_transition T j hj I₀ E₀ s U₀ t)
            ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι)] := by
  have : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence_1.extend_by_product (t + 1)) :=
    IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV s (t + 1) ht
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toBlowupSequence_1.extend_by_product (t + 1)) := inferInstance
  have hex : (pullback_ideal_sheaf (s.toBlowupSequence_1.transition_map t) (s.toBlowupSequence_1.center t)).comap
        (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι =
      pullback_ideal_sheaf (local_stage_transition T j hj I₀ E₀ s U₀ t)
        ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) :=
    restrict_pullback_eq_stratum_ideal (s.toBlowupSequence_1.transition_map t) (s.toBlowupSequence_1.center t)
      (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t)
  have hst : ∀ D : (s.toBlowupSequence_1.extend_by_product t).IdealSheafData,
      (transform_ideal_sheaf (s.toBlowupSequence_1.transition_map t) (s.toBlowupSequence_1.center t) D).comap
          (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι =
        transform_ideal_sheaf (local_stage_transition T j hj I₀ E₀ s U₀ t)
          ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι)
          (D.comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) := fun D =>
    transform_restrict (s.toBlowupSequence_1.transition_map t) (s.toBlowupSequence_1.center t) D
      (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t)
  rw [s.local_index_lt t ht]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, hex]
  congr 1
  exact List.map_congr_left fun D _ => hst D

section h_arg_1958

variable (hres : scheme_resolution_property_3.{u}) (hno : noetherian_of_ideal_morphism_condition.{u})

def local_resolution_morphism [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) (t : ℕ) :
    (↑(local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t) : Scheme.{u}) ⟶ (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t :=
  (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι ≫ boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t

theorem boundary_resolution_restriction [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) (t : ℕ) :
    local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t =
      (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι ≫ boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t := rfl

theorem closed_immersion_clopen_stage [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))) (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) := by
  have hι : AlgebraicGeometry.IsClosedImmersion (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.closed_immersion_of_clopen (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t)
      (boundary_stage_locus_1 T j hj I₀ E₀ s U₀ hU t)
  have h_loc_6245 : AlgebraicGeometry.IsClosedImmersion (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) :=
    boundary_replacement_resolution hres hno T j hj I₀ E₀ s hpr t
  rw [boundary_resolution_restriction]
  exact @IsClosedImmersion.comp _ _ _ _ _ hι h_loc_6245

theorem resolve_boundary_step_comm [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) (t : ℕ) :
    local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t =
      local_stage_transition T j hj I₀ E₀ s U₀ t ≫ local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t := by
  have h1 := boundary_step_map_eq_comp hres hno T j hj I₀ E₀ s hpr t
  have h2 := stage_open_transition T j hj I₀ E₀ s U₀ t
  have e1 : local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t =
      (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t) := by
    rw [boundary_resolution_restriction]
    exact Category.assoc _ _ _
  have e2 : (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t) =
      (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toBlowupSequence_1.transition_map t ≫ boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) :=
    congrArg (fun g => (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ g) h1
  have spe_100 : (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toBlowupSequence_1.transition_map t ≫ boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) =
      ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toBlowupSequence_1.transition_map t) ≫
        boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t := (Category.assoc _ _ _).symm
  have finite_prime_condition_of_max_valuation_diff : ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toBlowupSequence_1.transition_map t) ≫
        boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t =
      (local_stage_transition T j hj I₀ E₀ s U₀ t ≫ (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) ≫
        boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t :=
    congrArg (fun f => f ≫ boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) h2.symm
  have integral_polynomial_hypothesis_of_aux_conditions : (local_stage_transition T j hj I₀ E₀ s U₀ t ≫ (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) ≫
        boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t =
      local_stage_transition T j hj I₀ E₀ s U₀ t ≫ local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t := by
    rw [boundary_resolution_restriction]
    exact Category.assoc _ _ _
  exact e1.trans (e2.trans (spe_100.trans (finite_prime_condition_of_max_valuation_diff.trans integral_polynomial_hypothesis_of_aux_conditions)))

theorem boundary_step_projection_comp [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) (t : ℕ) :
    local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t =
      (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι ≫ s.boundary_structure_morphism t := by
  have h1 : boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t =
      s.toBlowupSequence_1.structure_morphism_to_spec t ≫ replacement_morphism T j hj I₀ E₀ :=
    boundary_step_proj hres hno T j hj I₀ E₀ s hpr t
  have h2 : (s.toBlowupSequence_1.structure_morphism_to_spec t ≫ replacement_morphism T j hj I₀ E₀) ≫ T.structure_morphism_to_spec = s.boundary_structure_morphism t :=
    (Category.assoc (s.toBlowupSequence_1.structure_morphism_to_spec t) (replacement_morphism T j hj I₀ E₀) T.structure_morphism_to_spec).trans
      (IdealBoundarySequence.boundary_structure_map_eq s t).symm
  have h3 : (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structure_morphism_to_spec = s.boundary_structure_morphism t := by
    rw [h1]
    exact h2
  have key : boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
      boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t = s.boundary_structure_morphism t :=
    (Category.assoc (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) T.structure_morphism_to_spec).symm.trans h3
  have e1 : local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t =
      (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι ≫
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
          boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) := by
    rw [boundary_resolution_restriction]
    exact Category.assoc _ _ _
  exact e1.trans (congrArg (fun g => (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι ≫ g) key)

theorem boundary_step_restriction [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))) (t : ℕ)
    (ht : t < s.toBlowupSequence_1.length) :
    Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)) := by
  have hlen : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.length = s.toBlowupSequence_1.length := by
    rw [IdealSheafTowerWithProjections.compatible_tower_underlying, SchemeTowerOver.to_scheme_tower_length]
  have h_lt_964 : t < (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.length := by
    rw [hlen]; exact ht
  have h_le_5982 : t + 1 ≤ (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.length := h_lt_964
  have : AlgebraicGeometry.IsNoetherian
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    tower_resolution_of_center_condition (T.boundary.get ⟨j, hj⟩).subschemeι
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr (t + 1) h_le_5982
  have : AlgebraicGeometry.IsLocallyNoetherian
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have exists_det_difference_representation : Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)) :=
    closed_immersion_tower_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr t h_lt_964
  have h := closed_square_ideal_image
      (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)
      (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1))
      (s.toBlowupSequence_1.transition_map t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
      (boundary_step_map_eq_comp hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t) (boundary_stage_locus_1 T j hj I₀ E₀ s U₀ hU t) exists_det_difference_representation
  rw [boundary_resolution_restriction, boundary_resolution_restriction, stage_open_le_preimage]
  exact h

private theorem boundary_tower_support (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) :
    ∀ t : ℕ, t ≤ s.toBlowupSequence_1.length →
      (((s.ideal t).support : Set ↥(s.toBlowupSequence_1.extend_by_product t))) ⊆
        ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSequence_1.extend_by_product t))) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact hsupp
  | succ n ih =>
      intro hn
      have hn' : n < s.toBlowupSequence_1.length := hn
      have h1 := s.support_transition_subset n hn'
      have h2 := ih (le_of_lt hn')
      intro x hx
      have hx1 : (s.toBlowupSequence_1.transition_map n).base x ∈
          (((s.ideal n).support : Set ↥(s.toBlowupSequence_1.extend_by_product n))) := h1 hx
      exact h2 hx1

private theorem boundary_center_support (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
    (t : ℕ) (ht : t < s.toBlowupSequence_1.length) :
    (((s.toBlowupSequence_1.center t).support : Set ↥(s.toBlowupSequence_1.extend_by_product t))) ⊆
      ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSequence_1.extend_by_product t))) := by
  intro x hx
  have h1 : x ∈ order_at_least_locus (s.ideal t) T.mult := s.invariant_boundary_lt_eq t ht hx
  have h2 : x ∈ order_at_least_locus (s.ideal t) 1 :=
    order_locus_antitone (s.ideal t) hm h1
  have h3 : x ∈ (s.ideal t).support := (order_one_locus_iff_support _ _).1 h2
  have h4 : x ∈ (((s.ideal t).support : Set ↥(s.toBlowupSequence_1.extend_by_product t))) := h3
  exact boundary_tower_support T j hj I₀ E₀ s U₀ hsupp t (le_of_lt ht) h4

private theorem ideal_image_comp {S X P : Scheme.{u}} (ι : S ⟶ X) (emb : X ⟶ P)
    (J : S.IdealSheafData) (Z : X.IdealSheafData) (blo_104 : ideal_sheaf_image_1 ι J = Z) :
    ideal_sheaf_image_1 (ι ≫ emb) J = ideal_sheaf_image_1 emb Z := by
  subst blo_104
  exact Scheme.IdealSheafData.map_comp J ι emb

theorem clopen_stage_support [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
    (t : ℕ) (ht : t < s.toBlowupSequence_1.length) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t =
      ideal_sheaf_image_1 (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) := by
  have nonvanishing_on_closed_ball_of_frequently : IsClosed ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSequence_1.extend_by_product t))) :=
    boundary_stage_locus_1 T j hj I₀ E₀ s U₀ hU t
  have : AlgebraicGeometry.IsClosedImmersion (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.closed_immersion_of_clopen _ nonvanishing_on_closed_ball_of_frequently
  have hsub : (((s.toBlowupSequence_1.center t).support : Set ↥(s.toBlowupSequence_1.extend_by_product t))) ⊆
      ((local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSequence_1.extend_by_product t))) :=
    boundary_center_support T j hj I₀ E₀ s U₀ hm hsupp t ht
  have h1 : ideal_sheaf_image_1 (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι
        ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι)
      = s.toBlowupSequence_1.center t :=
    ideal_image_comap_of_support_subset (s.toBlowupSequence_1.center t)
      (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t) nonvanishing_on_closed_ball_of_frequently hsub
  rw [boundary_resolution_of_noetherian, boundary_resolution_restriction]
  exact (ideal_image_comp (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι
    (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)
    ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι)
    (s.toBlowupSequence_1.center t) h1).symm

end h_arg_1958

end SchemeGeometry

end SchemeGeometry_7

end
